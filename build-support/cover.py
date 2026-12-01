"""Construct comparison forests and decision covers for the short-row certificates."""

from collections import defaultdict, deque
from dataclasses import dataclass


def build_components(n, holes):
    mask = sum(1 << i for i in holes)
    pairs = [(x, y) for x in range(n) for y in range(x + 1, n) if x not in holes and y not in holes]
    indices = {pair: i for i, pair in enumerate(pairs)}
    parent = list(range(len(pairs)))
    parity = [0] * len(pairs)
    rank = [0] * len(pairs)
    edges = defaultdict(list)

    def find(i):
        if parent[i] != i:
            old = parent[i]
            parent[i], inherited = find(old)
            parity[i] ^= inherited
        return parent[i], parity[i]

    primitive_count = 0
    for j in range((n + 1) // 2):
        b = 2 * j + 1
        for d in range(1, (n - 1) // (2 * b) + 1):
            for a in range(n - 2 * b * d):
                center = a + b * d
                support = {center} | {a + 2 * k * d for k in range(b + 1)}
                if support & holes:
                    continue
                for i in range(1, b + 1):
                    point = a + 2 * i * d
                    p = indices[min(point, center), max(point, center)]
                    q = indices[a, center]
                    flip = int(point > center)
                    primitive_count += 1
                    rp, pp = find(p)
                    rq, pq = find(q)
                    if rp == rq:
                        if pp ^ pq != flip:
                            raise ValueError((a, b, d, i))
                        continue
                    if rank[rp] < rank[rq]:
                        rp, rq = rq, rp
                    parent[rq] = rp
                    parity[rq] = pp ^ pq ^ flip
                    if rank[rp] == rank[rq]:
                        rank[rp] += 1
                    witness = {"a": a, "b": b, "d": d, "i": i}
                    edges[p].append((q, flip, witness, q))
                    edges[q].append((p, flip, witness, q))

    components = defaultdict(list)
    for i in range(len(pairs)):
        components[find(i)[0]].append(i)
    output = []
    singleton_count = 0
    for members in sorted(components.values(), key=lambda values: pairs[min(values)]):
        if len(members) == 1:
            singleton_count += 1
            continue
        representative = min(members)
        queue = deque([representative])
        positions = {representative: 0}
        relative_parity = {representative: 0}
        records = [{"pair": list(pairs[representative]), "parent": 0, "witness": None}]
        while queue:
            node = queue.popleft()
            for other, flip, witness, primitive_base in sorted(edges[node], key=lambda edge: pairs[edge[0]]):
                if other in positions:
                    continue
                relative_parity[other] = relative_parity[node] ^ flip
                pair = pairs[other]
                oriented = pair[::-1] if relative_parity[other] else pair
                base_parity = relative_parity[primitive_base]
                records.append({"pair": list(oriented), "parent": positions[node],
                                "witness": {**witness, "flip": bool(base_parity)}})
                positions[other] = len(records) - 1
                queue.append(other)
        output.append({"representative": list(pairs[representative]), "pairs": records})
    summary = {"length": n, "hole_mask": mask, "holes": sorted(holes),
               "primitive_links": primitive_count, "groups": len(output),
               "comparison_pairs": sum(len(group["pairs"]) for group in output),
               "forest_edges": sum(len(group["pairs"]) - 1 for group in output),
               "singletons": singleton_count,
               "largest_group": max((len(group["pairs"]) for group in output), default=0)}
    return {**summary, "components": output}


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


@dataclass(frozen=True)
class PathStep:
    pair: tuple
    root: tuple
    guard: int
    parent: int
    reflection: tuple


class Geometry:
    """Intern guarded paths, including paths inherited from another hole mask or length."""

    def __init__(self):
        self.paths = []
        self.by_pair = defaultdict(list)

    def bind(self, n, holes, components):
        indices = {}
        forbidden = holes | ~((1 << n) - 1)
        for component in components:
            root = tuple(component["pairs"][0]["pair"])
            parents = []
            for rec in component["pairs"]:
                pair = tuple(rec["pair"])
                key = pair, root
                idx = next((j for j in self.by_pair[key] if not self.paths[j].guard & forbidden), None)
                if idx is None:
                    guard = (1 << pair[0]) | (1 << pair[1])
                    w = rec["witness"]
                    if w:
                        parent = parents[rec["parent"]]
                        a, b, d, i = (w[k] for k in ("a", "b", "d", "i"))
                        guard |= self.paths[parent].guard | (1 << (a+b*d))
                        guard |= sum(1 << (a+2*j*d) for j in range(b+1))
                        reflection = a, b, d, i, w["flip"]
                    else:
                        parent, reflection = -1, ()
                    idx = len(self.paths)
                    self.paths.append(PathStep(pair, root, guard, parent, reflection))
                    self.by_pair[key].append(idx)
                parents.append(idx)
                indices[pair] = idx
        return indices


@dataclass(frozen=True)
class Node:
    yes: int
    no: int
    rule: tuple


class Search:
    def __init__(self, geometry, n, mask, bounds):
        components = build_components(n, {i for i in range(n) if mask >> i & 1})["components"]
        self.path_id = geometry.bind(n, mask, components)
        self.paths = geometry.paths
        self.present = ((1 << n)-1) ^ mask
        self.groups = []
        weights = [0] * n
        for component in components:
            neighbors = defaultdict(int)
            for rec in component["pairs"]:
                x, y = rec["pair"]
                neighbors[1 << x] |= 1 << y
                weights[x] += 1
                weights[y] += 1
            self.groups.append(sorted(neighbors.items()))
        self.priority = [1 << x for x in sorted(range(n), key=lambda x: -weights[x]) if not (mask >> x & 1)]
        self.goals = []
        for bound in bounds:
            q = bound["gap"]
            terms = []
            for gap, factor in ([(q, 1)] if bound["kind"] == "single" else [(q, 2), (2*q, 4)]):
                present = self.present & (self.present >> gap)
                missing = max(0, n-gap) - present.bit_count()
                terms.append((gap, present, factor, missing))
            self.goals.append((bound["upper"], terms))
        self.nodes = []
        self.cubes = {}

    def within_bounds(self, t, f):
        for upper, terms in self.goals:
            score = sum(k * (missing + 2 * (edges & ~((t & (t >> q)) | (f & (f >> q)))).bit_count())
                        for q, edges, k, missing in terms)
            if score > upper:
                return False
        return True

    def node(self, t, f, rule):
        key = t, f
        if key not in self.cubes:
            self.cubes[key] = len(self.nodes)
            self.nodes.append(Node(t, f, rule))
        return self.cubes[key]

    def score_leaf(self, t, f):
        for bit in bits(t | f):
            if self.within_bounds(t & ~bit, f & ~bit):
                t &= ~bit
                f &= ~bit
        return self.node(t, f, ("score",))

    def path(self, x, y):
        return self.path_id[x.bit_length()-1, y.bit_length()-1]

    def cycle(self, arcs):
        t = f = 0
        for source, _, flip in arcs:
            x, y = self.paths[source].pair
            if flip:
                x, y = y, x
            t |= 1 << x
            f |= 1 << y
        return self.node(t, f, ("cycle", tuple(arcs)))

    def opposed(self, source, target, flip):
        """Two pairs in one comparison component cannot cross a cut in opposite directions."""
        return self.cycle([(source, target, flip), (target, target, not flip)])

    def split(self, bit, yes, no):
        """Resolve on one mark. An already sufficient child makes the other branch redundant."""
        left, right = self.nodes[yes], self.nodes[no]
        if not left.yes & bit:
            return yes
        if not right.no & bit:
            return no
        t = (left.yes & ~bit) | right.yes
        f = left.no | (right.no & ~bit)
        return self.node(t, f, ("split", bit.bit_length()-1, yes, no))

    def witness(self, group, t, f):
        for x, ys in group:
            opp = ys & (f if x & t else t if x & f else 0)
            if opp:
                return self.path(x, opp & -opp), bool(x & f)
        return None

    def cycle_at(self, t, f):
        edges = defaultdict(dict)
        for group in self.groups:
            witness = self.witness(group, t, f)
            if witness is None:
                continue
            src, flip = witness
            for x, ys in group:
                for y in bits(ys):
                    a, b = (y, x) if flip else (x, y)
                    edges[a][b] = (src, self.path(x, y), flip)
        # Prefer a short cycle: its crossing pairs make a smaller forbidden pattern.
        best = None
        for start in edges.copy():
            paths = {start: ()}
            todo = deque([start])
            while todo:
                x = todo.popleft()
                if best and len(paths[x]) + 1 >= len(best):
                    continue
                for y, arc in edges[x].items():
                    if y == start:
                        best = paths[x] + (arc,)
                        break
                    if y not in paths:
                        paths[y] = paths[x] + (arc,)
                        todo.append(y)
        if best is None:
            raise ValueError(f"over-budget completion without a rank cycle: {t:#x}")
        return self.cycle(best)

    def search(self, t, f):
        forced = []
        result = None
        while result is None:
            if self.within_bounds(t, f):
                result = self.score_leaf(t, f)
                break
            old = t | f
            for group in self.groups:
                witness = self.witness(group, t, f)
                if witness is None:
                    continue
                src, flip = witness
                for x, ys in group:
                    # One crossing fixes the orientation of the entire component.
                    # A cut is closed under predecessors on its marked side.
                    same, opp = (f, t) if flip else (t, f)
                    if x & opp:
                        conflict = ys & same
                        if conflict:
                            other = self.path(x, conflict & -conflict)
                            result = self.opposed(src, other, flip)
                            break
                        for y in bits(ys & ~(t | f)):
                            forced.append((y, flip, src, self.path(x, y), flip))
                            if flip:
                                t |= y
                            else:
                                f |= y
                    elif not (x & same) and ys & same:
                        y = ys & same
                        forced.append((x, not flip, src, self.path(x, y & -y), flip))
                        if flip:
                            f |= x
                        else:
                            t |= x
                if result is not None:
                    break
            if result is None and (t | f) == old:
                free = self.present & ~old
                if not free:
                    result = self.cycle_at(t, f)
                else:
                    bit = next(x for x in self.priority if x & free)
                    result = self.split(bit, self.search(t | bit, f), self.search(t, f | bit))
        for bit, value, src, dst, flip in reversed(forced):
            used = self.nodes[result].yes if value else self.nodes[result].no
            if used & bit:
                ban = self.opposed(src, dst, flip)
                result = self.split(bit, result, ban) if value else self.split(bit, ban, result)
        return result

    def finish(self, seeds=None):
        pivot = self.priority[0] if self.priority else 1
        starters = [(pivot, 0)] if seeds is None else seeds
        roots = [self.search(t, f) for t, f in starters]
        for root, (t, f) in zip(roots, starters, strict=True):
            assert not (self.nodes[root].yes & ~t or self.nodes[root].no & ~f)
        # Only serialize the sub-DAG used in a root derivation.
        used = set()
        def visit(i):
            if i in used:
                return
            used.add(i)
            rule = self.nodes[i].rule
            if rule[0] == "split":
                visit(rule[2])
                visit(rule[3])
        for root in roots:
            visit(root)
        ids = {i: j for j, i in enumerate(sorted(used))}
        out = []
        for i in sorted(used):
            node = self.nodes[i]
            r = node.rule
            if r[0] == "split":
                node = Node(node.yes, node.no, (r[0], r[1], ids[r[2]], ids[r[3]]))
            out.append(node)
        return pivot.bit_length()-1, [ids[r] for r in roots], out


def end_seeds(n, q, mask):
    """Orient crossing boundary edges up to simultaneous interchange of the marks."""
    edges = [(1 << x, 1 << y) for x, y in ((0, q), (n-1-q, n-1))
             if not mask & ((1 << x) | (1 << y))]
    if not edges:
        return None
    seeds = [edges[0]]
    for x, y in edges[1:]:
        seeds = [(t | a, f | b) for t, f in seeds for a, b in [(x, y), (y, x)]
                 if not (t | a) & (f | b)]
    return seeds

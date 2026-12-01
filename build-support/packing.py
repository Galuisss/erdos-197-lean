"""Encode the five little-endian bit-plane arrays consumed by ShortCoverLiterals."""

from array import array
from collections import defaultdict
import ctypes as ct
from pathlib import Path

from cover import Geometry, Search, end_seeds

OUT = Path(__file__).resolve().parents[1] / ".lake/short-cover-walk"
native = ct.CDLL(str(OUT / "columns.so"))
word = ct.c_uint64
integer = ct.c_int
native.transpose.argtypes = [ct.POINTER(word), integer, integer, integer, ct.POINTER(word)]
native.route_dest.argtypes = [ct.POINTER(integer), integer, ct.POINTER(word)]
native.transpose.restype = native.route_dest.restype = None


def planes(values, count, width):
    rows = array("Q", values)
    stride = (width + 63) // 64
    cols = (word * (stride * count))()
    native.transpose((word * len(rows)).from_buffer(rows), len(rows), count, stride, cols)
    return [int.from_bytes(chunk, "little") for chunk in chunks(cols, stride * 8)]


def chunks(words, size):
    data = bytes(words)
    return (data[i:i+size] for i in range(0, len(data), size))


def controls(keys, writes, reads):
    width = len(keys)
    order = sorted(range(width), key=lambda i: (keys[i], writes <= i < writes + reads))
    dest = (integer * width)()
    for j, i in enumerate(order):
        dest[i] = j
    height = width.bit_length() - 1
    stride = (width + 63) // 64
    stages = (word * ((2 * height - 1) * stride))()
    native.route_dest(dest, height, stages)
    return [int.from_bytes(chunk, "little") for chunk in chunks(stages, stride * 8)]


def walk(paths, nodes, missing):
    used = set()
    for node in nodes:
        if node.rule[0] == "cycle":
            for u, v, _ in node.rule[1]:
                for index in (u, v):
                    while index >= 0 and index not in used:
                        used.add(index)
                        index = paths[index].parent
    children = defaultdict(list)
    for index in sorted(used):
        children[paths[index].parent].append(index)

    keys, records, first = [], [], {}

    def emit(index, reflection=()):
        node = paths[index]
        x, y = node.pair
        rx, ry = node.root
        key = x | y << 6 | rx << 12 | ry << 18
        record = key
        if reflection:
            a, b, d, i, flip = reflection
            center, point = a + b*d, a + 2*i*d
            base = (center, a) if flip else (a, center)
            reflected = (center, point) if flip else (point, center)
            forward = node.pair == reflected
            previous = keys[-1] & 63, (keys[-1] >> 6) & 63
            assert (previous, node.pair) == ((base, reflected) if forward else (reflected, base))
            record |= a << 24 | b << 30 | d << 36 | i << 42 | flip << 48 | forward << 49
            for j, p in enumerate(missing):
                if a <= p <= a + 2*b*d:
                    k = (p-a) // (2*d)
                    assert a + 2*k*d < p < a + 2*(k+1)*d
                    record |= k << (50 + 6*j)
        first.setdefault(index, len(records))
        records.append(record)
        keys.append(key)

    def visit(index, return_to_parent):
        for j, child in enumerate(children[index]):
            backtrack = return_to_parent or j+1 < len(children[index])
            edge = paths[child].reflection
            emit(child, edge)
            visit(child, backtrack)
            if backtrack:
                emit(index, edge)

    for root in children[-1]:
        emit(root)
        visit(root, False)

    # Bit 24 distinguishes active comparison keys from table padding.
    flipped = [((k >> 6) & 63) | (k & 63) << 6 | ((k >> 18) & 63) << 12 |
               ((k >> 12) & 63) << 18 for k in keys]
    return [k | 1 << 24 for k in keys + flipped], records, first


def blobs(length, holes, bounds, inherit):
    missing = [p for p in range(length) if holes >> p & 1]
    seeds = end_seeds(length, bounds[0]["gap"], holes) if inherit else None
    forest = Geometry()
    _, _, nodes = Search(forest, length, holes, bounds).finish(seeds)
    geom_keys, records, first = walk(forest.paths, nodes, missing)
    count, steps = len(nodes), len(records)
    key_bits = count.bit_length()
    left, right = [0] * count, [0] * count
    filler = geom_keys[0] if steps else 0
    refs_a, refs_b = [filler] * count, [filler] * count

    def occurrence(index, flip):
        return first[index] + steps * flip

    for j, node in enumerate(nodes):
        rule = node.rule
        if rule[0] == "split":
            left[j], right[j] = rule[2:]
        elif rule[0] == "cycle":
            arcs = rule[1]
            u, v, flip = arcs[0]
            if len(arcs) == 2 and arcs[1] == (v, v, not flip):
                refs_a[j] = geom_keys[occurrence(u, flip)]
                refs_b[j] = geom_keys[occurrence(v, flip)]

    output = []

    def blob(values, size):
        output.append(b"".join(v.to_bytes(size, "little") for v in values))

    def table(keys, cols, writes, reads):
        size = len(keys) // 8
        blob(cols, size)
        blob(controls(keys, writes, reads), size)

    width = max(8, 1 << (3*count-1).bit_length())
    keys = list(range(count)) + left + right + [(1 << key_bits)-1] * (width-3*count)
    cols = planes(keys, key_bits, width)
    for side in ("yes", "no"):
        words = [getattr(node, side) for node in nodes]
        cols.extend(planes(words + [words[i] for i in left] + [words[i] for i in right], length, width))
    table(keys, cols, count, 2*count)

    geom_width = max(8, 1 << (2*steps+2*count-1).bit_length())
    if steps:
        keys = geom_keys + refs_a + refs_b + [0] * (geom_width-2*steps-2*count)
        table(keys, planes(keys, 25, geom_width), 2*steps, 2*count)
    else:
        blob([], 0)
        blob([], 0)
    step_width = (steps + 7) // 8 * 8
    metadata = planes([word >> 24 for word in records], 26 + 6*len(missing), step_width) if steps else []
    blob(metadata, step_width // 8)

    return output

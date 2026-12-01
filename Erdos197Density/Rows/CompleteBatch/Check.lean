module
public import Erdos197Density.Rows.ShortCoverWalk.Tables

@[expose] public section
namespace Erdos197Density.Rows.CompleteBatch

structure Table where
  size : Nat
  cols : List Nat

def Table.mask (t : Table) := 2^t.size-1
def Table.col (t : Table) (p : Nat) := t.cols.getD p 0
def Table.candidate (t : Table) (n : Nat) (b : Bool) (p : Nat) :=
  if p < n then t.col p else if b then t.mask else 0

structure Group where
  start : Nat
  step : Nat
  len : Nat
  edges : List (Nat × Nat)

/-- Two local byte indices per comparison, in little-endian order. -/
def unpackEdges : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | count+1, bits => (bits % 256, (bits >>> 8) % 256) :: unpackEdges count (bits >>> 16)

def Group.ok (g : Group) (n : Nat) : Bool :=
  0 < g.step && g.start + g.step*(g.len-1) < n && g.edges.all fun (e,o) =>
    e < g.len && o < g.len && e%2 == 0 && o%2 == 1 &&
      (max e o ≤ 2*min e o || 2*max e o ≤ min e o + (g.len-1))

def Group.flags (g : Group) (c : Nat → Nat) :=
  g.edges.foldl (fun (ps : Nat × Nat) (e,o) =>
    let a := c (g.start + g.step*e)
    let b := c (g.start + g.step*o)
    let neq := a ^^^ b
    (ps.1 ||| (a &&& neq),ps.2 ||| (b &&& neq))) (0,0)

def rejects (c : Nat → Nat) (groups : List Group) :=
  groups.foldl (fun z g => let (a,b) := g.flags c; z ||| (a &&& b)) 0

/-- The destination bits specify which live rows copy from a higher position. -/
structure Move where
  shift : Nat
  dest : Nat

def Move.stay (s : Move) (live : Nat) := live ^^^ (live &&& (s.dest <<< s.shift))
def Move.next (s : Move) (live : Nat) := s.stay live ||| s.dest
def Move.copy (s : Move) (x : Nat) := x ^^^ ((x ^^^ (x >>> s.shift)) &&& s.dest)

def movesOK (limit : Nat) : Nat → List Move → Bool
  | live, [] => Wire.sub live limit
  | live, s::ss => (s.stay live &&& s.dest) == 0 && movesOK limit (s.next live) ss

def route (moves : List Move) (x : Nat) := moves.foldl (fun v s => s.copy v) x

structure Half where
  keep : Nat
  groups : List Group
  moves : List Move

def Half.check (c : Half) (n : Nat) (prev next : Table) (b : Bool) (off count : Nat) :=
  let m := 2^count-1
  c.groups.all (fun g => g.ok (n+1)) &&
  Wire.sub prev.mask (c.keep ||| rejects (prev.candidate n b) c.groups) &&
  movesOK m c.keep c.moves &&
  ((next.col n >>> off) &&& m) == (if b then m else 0) &&
  (List.range n).all (fun p => ((route c.moves (prev.col p) ^^^ (next.col p >>> off)) &&& m) == 0)

def stepOK (n : Nat) (prev next : Table) (cut : Nat) (lo hi : Half) :=
  cut ≤ next.size && lo.check n prev next false 0 cut && hi.check n prev next true cut (next.size-cut)

def equalCols (t : Table) (n q : Nat) :=
  (List.range (n-q)).map fun p => t.mask ^^^ (t.col p ^^^ t.col (p+q))

def scoreOK (t : Table) (n : Nat) (joint : Bool) (q u : Nat) :=
  let weight := if joint then 4 else 2
  let top := if joint then 4*(n-q)+8*(n-2*q) else 2*(n-q)
  let need := (top-u+(weight-1))/weight
  need < 1024 && Wire.sub t.mask (Compact.scoreDigits 10 need t.mask (equalCols t n q)
    (if joint then equalCols t n (2*q) else []))

def Link (n : Nat) (prev next : Table) : Prop :=
  ∃ cut lo hi, stepOK n prev next cut lo hi = true

inductive Reachable : Nat → Table → Prop
  | seed : Reachable 0 ⟨1,[]⟩
  | next {n prev out} : Reachable n prev → Link n prev out → Reachable (n+1) out

def Certified (n : Nat) (goals : List (Bool × Nat × Nat)) : Prop :=
  ∃ t, Reachable n t ∧ goals.all (fun (joint,q,u) => scoreOK t n joint q u) = true

end Erdos197Density.Rows.CompleteBatch

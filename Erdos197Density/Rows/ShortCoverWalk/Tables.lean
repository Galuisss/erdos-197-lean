module
public import Erdos197Density.Rows.ShortCoverWalk.Trace
public import Erdos197Density.Rows.ShortCoverWalk.Fields

@[expose] public section

/-! Packed table, leaf, and root checks for short-row comparison walks. -/

namespace Wire

structure Stage where
  d : Nat
  m : Nat

def Stage.ok (s : Stage) (width : Nat) : Bool :=
  (s.m &&& (s.m <<< s.d)) == 0 && (s.m <<< s.d) < 2^width

def Stage.apply (s : Stage) (x : Nat) : Nat :=
  let z := (x ^^^ (x >>> s.d)) &&& s.m
  (x ^^^ z) ^^^ (z <<< s.d)

def route (stages : List Stage) (x : Nat) := stages.foldl (fun a s => s.apply a) x

def sub (a b : Nat) : Bool := (a &&& b) == a

end Wire

namespace Packed
open Wire

/-- Repeat a column mask in equal-width blocks. Doubling uses logarithmically many shifts. -/
def repeatPow (width : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => let y := repeatPow width k x
              y ||| (y <<< (width <<< k))

def routeAll (width logCols : Nat) (stages : List Stage) (x : Nat) : Nat :=
  stages.foldl (fun a s => Stage.apply ⟨s.d, repeatPow width logCols s.m⟩ a) x

def joinedAll (width logCols : Nat) (stages : List Stage) (readsAfter x : Nat) : Bool :=
  let v := routeAll width logCols stages x
  ((repeatPow width logCols readsAfter) &&& (v ^^^ (v <<< 1))) == 0

/-- Fold field memberships, detecting repeated choices for a split. -/
def disjointCols (width n : Nat) (p : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k+1, seen =>
    let col := (p >>> (k*width)) &&& (2^n-1)
    ((col &&& seen) == 0) && disjointCols width n p k (seen ||| col)

def orCols (w n : Nat) (p : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => ((p >>> (k*w)) &&& (2^n-1)) ||| orCols w n p k

/-- All cubes and requested child cubes sit in the very columns checked by the join. -/
def splitsOK (width n len kb lg : Nat) (active x : Nat) : Bool :=
  let ar := repeatPow width lg active
  let cut := (2^(width*len) - 1)
  let y := (x >>> (width*kb)) &&& cut
  let f := (x >>> (width*(kb+len))) &&& cut
  let lY := ar &&& (y >>> n)
  let lF := ar &&& (f >>> n)
  let rY := ar &&& (y >>> (2*n))
  let rF := ar &&& (f >>> (2*n))
  let extra := lY ^^^ (lY &&& y)
  let extraR := rF ^^^ (rF &&& f)
  let eq := (extra == extraR) && sub lF f && sub rY y
  eq && disjointCols width n extra len 0 && (orCols width n extra len == active)

def lessPlanes (width x active offset : Nat) : Nat → Nat
  | 0 => 0
  | j+1 =>
    let p := active &&& (x >>> (width*j))
    let c := active &&& (x >>> (width*j+offset))
    (p ^^^ (p &&& c)) ||| (lessPlanes width x active offset j &&& (active ^^^ (p ^^^ c)))

def idLess (width kb x active offset : Nat) := lessPlanes width x active offset kb == active

end Packed

namespace Leaves
open Packed Wire

def col (x w bits k off : Nat) : Nat := (x >>> (w*k+off)) &&& (2^bits-1)

def slice (x w start length : Nat) : Nat :=
  (x >>> (w*start)) &&& (2^(w*length)-1)

/-- Variable selection of an endpoint bit in every row simultaneously. -/
def selectPlanes (c w n ix iW off field : Nat) : Nat → Nat
  | 0 => c
  | j+1 =>
    let v := selectPlanes c w n ix iW off field j
    let cm := repeatPow w 6 (col ix iW n (field+j) off)
    v ^^^ ((v ^^^ (v >>> (w <<< j))) &&& cm)

def select (c w n ix iW off field : Nat) :=
  selectPlanes c w n ix iW off field 6 &&& (2^n-1)

def opposedOK (geom : Nat) (gw count cycles cubes cw n k len : Nat) : Bool :=
  let off1 := count
  let off2 := count+n
  let eq := (List.range 12).all (fun j =>
    ((col geom gw n (12+j) off1 ^^^ col geom gw n (12+j) off2) &&& cycles) == 0)
  let y := slice cubes cw k len
  let f := slice cubes cw (k+len) len
  eq && sub cycles (select y cw n geom gw off1 0) &&
    sub cycles (select f cw n geom gw off1 6) &&
    sub cycles (select f cw n geom gw off2 0) &&
    sub cycles (select y cw n geom gw off2 6)

def rootOK (x w n k len root pivot : Nat) : Bool :=
  let cube := Erdos197Density.Rows.ShortCover.WalkTable.field x w root
  root < n && (sub (cube k len) (2^pivot) && sub (cube (k+len) len) 0)
end Leaves



namespace Boundary
open Packed Wire Leaves

open Erdos197Density.Rows.ShortCover.WalkTable

def edgeOK (g gw G x cw n k len row a b : Nat) : Bool :=
  let source := pairAt g gw a 0
  a < G && b < G && row < n && pairAt g gw a 12 == pairAt g gw b 12 &&
    x.testBit (cw*(k+source.1)+row) && x.testBit (cw*(k+len+source.2)+row)

def cycleFrom (g gw G x cw n k len row start : Nat) : Nat → List (Nat × Nat) → Bool
  | current, [] => current == start
  | current, (a,b)::tail =>
    let target := pairAt g gw b 0
    current == target.1 && edgeOK g gw G x cw n k len row a b &&
      cycleFrom g gw G x cw n k len row start target.2 tail

def cycleOK (g gw G x cw n k len row : Nat) (arcs : List (Nat × Nat)) : Bool :=
  match arcs with
  | [] => false
  | (_,b)::_ =>
    let start := (pairAt g gw b 0).1
    cycleFrom g gw G x cw n k len row start start arcs

def longOK (g gw G x cw n k len mask : Nat) (cases : List (Nat × List (Nat × Nat))) : Bool :=
  (cases.foldl (fun s p => s ||| (1 <<< p.1)) 0 == mask) &&
  cases.all (fun p => p.1 < n && cycleOK g gw G x cw n k len p.1 p.2)

def cubeAt (x cw k len row : Nat) := (field x cw row k len, field x cw row (k+len) len)

def mark (p : Nat) (v : Bool) (c : Nat × Nat) : Nat × Nat :=
  if v then (c.1 ||| 2^p,c.2) else (c.1,c.2 ||| 2^p)

def endBits (last q : Nat) (a b c d : Bool) :=
  mark last d (mark (last-q) c (mark q b (mark 0 a (0,0))))

def endRootsCached (x cw n k len q holes : Nat) (roots : List (Nat × Nat × Nat)) : Bool :=
  roots.all (fun (r,t,f) => r<n && cubeAt x cw k len r == (t,f)) &&
  [false,true].all fun a => [false,true].all fun b =>
  [false,true].all fun c => [false,true].all fun d =>
    let last := len-1
    let seed := endBits last q a b c d
    (!holes.testBit 0 && !holes.testBit q && (a == b)) ||
    (!holes.testBit (last-q) && !holes.testBit last && (c == d)) ||
    ((seed.1 &&& seed.2) != 0) ||
    roots.any (fun (_,t,f) =>
      (sub t seed.1 && sub f seed.2) || (sub t seed.2 && sub f seed.1))
end Boundary

namespace Compact
open Packed Wire Leaves Boundary

def stages (width ctrl : Nat) : List Stage :=
  let h := width.log2
  let m := 2^width-1
  (List.range (2*h-1)).map fun i => ⟨2^(min i (2*h-2-i)), (ctrl >>> (i*width)) &&& m⟩

def joinedTable (w lg nSrc nReads ctrl x : Nat) : Bool :=
  let st := stages w ctrl
  let inputs := ((2^nReads-1) <<< nSrc)
  let o := route st inputs
  nSrc+nReads ≤ w && st.all (fun s => s.ok w) && !o.testBit 0 &&
    joinedAll w lg st o x

def terms (w n len q holes y f : Nat) : Nat × List Nat :=
  let same := (y &&& (y >>> (q*w))) ||| (f &&& (f >>> (q*w)))
  (List.range (len-q)).foldl (fun (miss, xs) i =>
    if holes.testBit i || holes.testBit (i+q) then (miss+1,xs)
    else (miss,(col same w n i 0)::xs)) (0,[])

/-- A full adder on whole columns emits a carry column for the next digit. -/
def compress : List Nat → Nat → List Nat → Nat × List Nat
  | [], b, cs => (b,cs)
  | [a], b, cs => (a ^^^ b, (a &&& b)::cs)
  | a::b::rest, c, cs =>
    let z := a ^^^ b
    compress rest (z ^^^ c) (((a &&& b) ||| (z &&& c))::cs)

def scoreDigits : Nat → Nat → Nat → List Nat → List Nat → Nat
  | 0, _, ge, _, _ => ge
  | fuel+1, need, ge, rest, extra =>
    let (digit,cs) := compress rest 0 extra
    let next := if need % 2 = 1 then ge &&& digit else ge ||| digit
    scoreDigits fuel (need/2) next cs []

def score (joint : Bool) (y f w n len q holes upper active : Nat) : Bool :=
  let (holes1,es) := terms w n len q holes y f
  let (holes2,extra) := if joint then terms w n len (2*q) holes y f else (0,[])
  let u := 2*(len-q)-holes1
  let max := if joint then 2*u+4*(2*(len-2*q)-holes2) else u
  let weight := if joint then 4 else 2
  let need := ((max-upper)+(weight-1))/weight
  need < 256 && (scoreDigits 8 need active es extra &&& active) == active

end Compact

namespace Walk
open Packed Wire Leaves Boundary Compact
structure Inputs where
  len : Nat
  holes : Nat
  n : Nat
  k : Nat
  w : Nat
  g : Nat
  gw : Nat
  split : Nat
  cycle : Nat
  long : Nat
  cubes : Nat
  ctrl : Nat
  geom : Nat
  gctrl : Nat
  geometry : Nat
  missing : List Nat
  goals : List (Bool × Nat × Nat)
  longs : List (Nat × List (Nat × Nat))

namespace Inputs
def used (t : Inputs) := t.split ||| t.cycle ||| t.long
def full (t : Inputs) := 2^t.n-1
def activeScores (t : Inputs) := t.full ^^^ t.used
def colsLog (t : Inputs) := (t.k+2*t.len-1).log2+1
def lenLog (t : Inputs) := (t.len-1).log2+1
def shape (t : Inputs) : Bool :=
  t.len ≤ 63 && 3*t.n ≤ t.w && 2*t.g+2*t.n ≤ t.gw &&
    t.k+2*t.len ≤ 2^t.colsLog && t.len ≤ 2^t.lenLog && t.used ≤ t.full
def splits (t : Inputs) :=
  joinedTable t.w t.colsLog t.n (2*t.n) t.ctrl t.cubes &&
    idLess t.w t.k t.cubes t.split t.n && idLess t.w t.k t.cubes t.split (2*t.n) &&
    splitsOK t.w t.n t.len t.k t.lenLog t.split t.cubes &&
    (List.range t.k).all (fun j => sub ((2^(t.w-3*t.n)-1) <<< (3*t.n)) (col t.cubes t.w t.w j 0))
def paths (t : Inputs) :=
  joinedTable t.gw 5 (2*t.g) (2*t.n) t.gctrl t.geom &&
    col t.geom t.gw (2*t.g) 24 0 == 2^(2*t.g)-1 &&
    col t.geom t.gw (2*t.n) 24 (2*t.g) == 2^(2*t.n)-1 &&
    col t.geom t.gw (t.gw-2*t.g-2*t.n) 24 (2*t.g+2*t.n) == 0 &&
    Trace.check ⟨t.g,t.gw,t.geom,t.geometry⟩ t.len t.holes t.missing &&
    opposedOK t.geom t.gw (2*t.g) t.cycle t.cubes t.w t.n t.k t.len
def checks (t : Inputs) :=
  t.shape && (t.split == 0 || t.splits) && ((t.cycle ||| t.long) == 0 || t.paths) &&
    longOK t.geom t.gw (2*t.g) t.cubes t.w t.n t.k t.len t.long t.longs &&
    t.goals.all (fun (joint,q,u) => score joint (slice t.cubes t.w t.k t.len)
      (slice t.cubes t.w (t.k+t.len) t.len) t.w t.n t.len q t.holes u t.activeScores)
end Inputs

structure Job where
  data : Inputs
  inherited : Bool
  roots : List (Nat × Nat × Nat)
  pivot : Nat

def Job.starts (j : Job) :=
  let t := j.data
  if j.inherited then endRootsCached t.cubes t.w t.n t.k t.len
    (t.goals.head?.map (fun z => z.2.1) |>.getD 0) t.holes j.roots
  else j.roots.any (fun (i,_,_) => rootOK t.cubes t.w t.n t.k t.len i j.pivot)

def Job.check (j : Job) := j.data.checks && j.starts

/-- Only this small statement crosses a numerical shard's module boundary. -/
def Accepted (len holes : Nat) (goals : List (Bool × Nat × Nat)) (inh : Bool) : Prop :=
  ∃ j : Job, j.check = true ∧ j.data.len = len ∧ j.data.holes = holes ∧
    j.data.goals = goals ∧ j.inherited = inh

end Walk

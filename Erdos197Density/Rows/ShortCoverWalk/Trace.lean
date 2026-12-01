module
public import Erdos197Density.Rows.ShortCoverWalk.Words

@[expose] public section

/-! A comparison walk whose keys are the source columns of the leaf lookup table. -/
namespace Walk.Trace
open Word

structure Data where
  count : Nat
  width : Nat
  keys : Nat
  steps : Nat

def ones (d : Data) := 2^d.count-1

def position (d : Data) (slot : Nat) : Word :=
  read d.keys d.width 0 d.count (6*slot) 6

def argument (d : Data) (field : Nat) (bits : Nat := 6) : Word :=
  read d.steps (((d.count+7)/8)*8) 0 d.count field bits

def eqv (d : Data) (x y : Word) := ones d ^^^ mismatch x y
def atMost (d : Data) (x y : Word) := le (ones d) x y (ones d)
def lt (d : Data) (x y : Word) := le (ones d) x y 0
def choose (d : Data) (control : Nat) (yes no : Word) :=
  add (mask control yes) (mask (ones d ^^^ control) no) 0
def prev (x : Word) : Word := x.map (· <<< 1)
def sub (x y : Nat) := (x &&& y) == x

def links (d : Data) :=
  ones d ^^^ (eqv d (position d 0) (position d 2) &&& eqv d (position d 1) (position d 3))

def positionsOK (d : Data) (len : Nat) :=
  let x := position d 0
  let y := position d 1
  let bound := constant (ones d) len 6
  sub (ones d) (lt d x bound &&& lt d y bound &&& mismatch x y)

def linkOK (d : Data) (len : Nat) :=
  let x := position d 0
  let y := position d 1
  let rx := position d 2
  let ry := position d 3
  let a := argument d 0
  let b := argument d 6
  let step := argument d 12
  let i := argument d 18
  let flip := (argument d 24 1).headD 0
  let direction := (argument d 25 1).headD 0
  let bd := mul b step
  let center := add a bd 0
  let far := add a (0 :: bd) 0
  let point := add a (0 :: mul i step) 0
  let u := choose d flip y x
  let v := choose d flip x y
  let pu := choose d flip (prev y) (prev x)
  let pv := choose d flip (prev x) (prev y)
  sub (links d) (eqv d rx (prev rx) &&& eqv d ry (prev ry) &&&
    b.headD 0 &&& mismatch step [] &&& atMost d i b &&& lt d far (constant (ones d) len 6) &&&
    eqv d v center &&& eqv d pv center &&&
    eqv d (choose d direction pu u) a &&& eqv d (choose d direction u pu) point)

def holeOK (d : Data) (p j : Nat) :=
  let x := position d 0
  let y := position d 1
  let a := argument d 0
  let b := argument d 6
  let step := argument d 12
  let h := constant (ones d) p 6
  let far := add a (0 :: mul b step) 0
  let k := argument d (26+6*j)
  let lo := add a (0 :: mul k step) 0
  let hi := add lo (0 :: step) 0
  sub (ones d) (mismatch x h &&& mismatch y h) &&
    sub (links d) (lt d h a ||| lt d far h ||| (lt d lo h &&& lt d h hi))

def flipped (d : Data) := (List.range 24).all fun j =>
  let other := if j%12 < 6 then j+6 else j-6
  ((d.keys >>> (d.width*j+d.count)) &&& ones d) == ((d.keys >>> (d.width*other)) &&& ones d)

def check (d : Data) (len holes : Nat) (missing : List Nat) :=
  len ≤ 63 && holes < 2^len && missing.foldl (fun z p => z ||| 2^p) 0 == holes &&
    missing.all (· < 64) && flipped d && positionsOK d len && !(links d).testBit 0 &&
    linkOK d len && missing.zipIdx.all (fun (p,j) => holeOK d p j)

end Walk.Trace

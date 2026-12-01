module
public import Init

@[expose] public section

/-! Little-endian bit planes. Each bit position represents one independent certificate record. -/
namespace Walk.Word
abbrev Word := List Nat

def read (data stride offset width : Nat) : Nat → Nat → Word
  | _, 0 => []
  | field, bits+1 =>
    (((data >>> (stride*field+offset)) &&& (2^width-1))) :: read data stride offset width (field+1) bits

def constant (ones v : Nat) (bits : Nat) : Word :=
  (List.range bits).map fun j => if v.testBit j then ones else 0

def mask (on_ : Nat) (x : Word) : Word := x.map (· &&& on_)

def addCarry : Word → Nat → Word
  | [], c => [c]
  | y::ys, c => (y ^^^ c) :: addCarry ys (y &&& c)

def add : Word → Word → Nat → Word
  | [], ys, c => addCarry ys c
  | x::xs, [], c => (x ^^^ c) :: add xs [] (x &&& c)
  | x::xs, y::ys, c =>
    let z := x ^^^ y
    (z ^^^ c) :: add xs ys ((x &&& y) ||| (z &&& c))

def mul (x : Word) : Word → Word
  | [] => []
  | b::bs => add (mask b x) (0 :: mul x bs) 0

def anyBit : Word → Nat
  | [] => 0
  | y::ys => y ||| anyBit ys

def mismatch : Word → Word → Nat
  | [], ys => anyBit ys
  | x::xs, [] => x ||| mismatch xs []
  | x::xs, y::ys => (x ^^^ y) ||| mismatch xs ys

/-- Compare from low to high, carrying the comparison of the less significant bits. -/
def le (ones : Nat) : Word → Word → Nat → Nat
  | [], ys, carry => anyBit ys ||| carry
  | x::xs, [], carry => le ones xs [] (carry &&& (ones ^^^ x))
  | x::xs, y::ys, carry =>
    le ones xs ys ((y ^^^ (y &&& x)) ||| (carry &&& (ones ^^^ (x ^^^ y))))

end Walk.Word

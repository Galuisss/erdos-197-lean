module
public import Init

@[expose] public section

namespace Erdos197Density.Rows.ShortCover.WalkTable

/-- Recover a scalar field from a little-endian list of bit planes. -/
def readBits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => (if f k then 2^k else 0) ||| readBits f k

def field (x w row start bits : Nat) := readBits (fun p => x.testBit (w*(start+p)+row)) bits

def pairAt (x w row start : Nat) := (field x w row start 6, field x w row (start+6) 6)
end Erdos197Density.Rows.ShortCover.WalkTable

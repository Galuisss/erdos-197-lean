import Erdos197Density.Rows.Components

/-! Fixed-mask comparison forests with primitive odd-reflection witnesses. -/

namespace Erdos197Density.Rows

def MaskPresent (length mask : ℕ) : Set ℕ :=
  {i | i < length ∧ mask.testBit i = false}

structure ShortForestNode where
  p : Comparison
  parent : ℕ
  root : ℕ
  a : ℕ
  b : ℕ
  d : ℕ
  i : ℕ
  flip : Bool

structure ShortComparisonForest where
  length : ℕ
  mask : ℕ
  size : ℕ
  node : ℕ → ShortForestNode

end Erdos197Density.Rows

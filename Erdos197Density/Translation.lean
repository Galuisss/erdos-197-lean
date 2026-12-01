import Erdos197Density.LayerColoring

/-! Translation interfaces for the fixed tail used in the construction. -/

namespace Erdos197Density

def translateToPositive (S : Set ℕ) (shift : ℕ) : Set ℕ :=
  {n | 1 ≤ n ∧ n + shift ∈ S}

def OmegaDiscrepancy (R B : Set ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ᶠ X : ℕ in Filter.atTop,
    2 ≤ X ∧ C * ((X : ℝ) / Real.log X) ≤ principalDiscrepancy R B X

end Erdos197Density

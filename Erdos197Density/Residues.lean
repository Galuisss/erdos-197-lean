import Erdos197Density.Basic

/-! Shared residue traces and closed-window / half-open-layer counts. -/

namespace Erdos197Density

noncomputable section
open Classical

def ResidueTrace (S : Set ℕ) (q r : ℕ) : Set ℕ :=
  {n | 1 ≤ n ∧ q * n + r ∈ S}

def intervalResidueCount (S : Set ℕ) (a b q r : ℕ) : ℕ :=
  intervalCount {n ∈ S | n % q = r % q} a b

def layerResidueCount (S : Set ℕ) (k X d a : ℕ) : ℕ :=
  ((Finset.Ico (2 ^ k) X).filter (fun n => n ∈ S ∧ n % d = a % d)).card

def residueDensityRatio (S : Set ℕ) (X q r : ℕ) : ℝ :=
  (q : ℝ) * (residueCount S X q r : ℝ) / X

def windowResidueDensityRatio (S : Set ℕ) (ratio : ℝ) (N q r : ℕ) : ℝ :=
  (q : ℝ) * (intervalResidueCount S N ⌊ratio * N⌋₊ q r : ℝ) /
    (intervalCount Positives N ⌊ratio * N⌋₊ : ℝ)

end
end Erdos197Density

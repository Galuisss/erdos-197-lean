import Erdos197Density.Basic

/-! Extremal occupancy fractions for multiplicative windows. -/

namespace Erdos197Density

noncomputable def windowDensityRatio (S : Set ℕ) (ratio : ℝ) (N : ℕ) : ℝ :=
  (intervalCount S N ⌊ratio * N⌋₊ : ℝ) /
    (intervalCount Positives N ⌊ratio * N⌋₊ : ℝ)

noncomputable def upperWindowDensity (S : Set ℕ) (ratio : ℝ) : ℝ :=
  Filter.limsup (windowDensityRatio S ratio) Filter.atTop

noncomputable def sigma (ratio : ℝ) : ℝ :=
  sSup {d | ∃ S, Permutable S ∧ upperWindowDensity S ratio = d}

end Erdos197Density

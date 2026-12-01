import Erdos197Density.DensityConsequences
import Erdos197Density.AlphaLower
import Erdos197Density.ExceptionalOrder
import Erdos197Density.ConstructionCounts

namespace Erdos197Density

/-- The construction supplies a permutable set of lower density one half. -/
theorem beta_lower_bound_of_construction (h : ConstructionStatement) : (1 / 2 : ℝ) ≤ beta :=
  beta_ge_half_of_construction h

/-- The strict deficit along doubling scales bounds every lower density. -/
theorem beta_upper_bound_of_doubling (h : DoublingDensityStatement) : beta ≤ (17 / 18 : ℝ) :=
  beta_le_of_doubling_density h

/-- Pointwise upper-density bounds pass to their supremum. -/
theorem alpha_upper_bound_of_pointwise
    (h : ∀ S : Set ℕ, Permutable S → upperDensity S ≤ (39 / 41 : ℝ)) :
    alpha ≤ (39 / 41 : ℝ) := alpha_le_of_upperDensity_le h

/-- Assemble the public density statement from the construction and its two upper bounds. -/
theorem densities_of_construction_and_upper_bounds (hconstruction : ConstructionStatement)
    (hupper : ∀ S : Set ℕ, Permutable S → upperDensity S ≤ (39 / 41 : ℝ))
    (hdoubling : DoublingDensityStatement) : DensityStatement :=
  ⟨alpha_lower_bound, alpha_upper_bound_of_pointwise hupper,
    beta_lower_bound_of_construction hconstruction, beta_upper_bound_of_doubling hdoubling, hdoubling⟩

namespace PhaseGrid

/-- The actual counting estimates and the two ordering thresholds produce one partition. -/
theorem construction_of_count_estimates
    (hcounts : ∀ tailIndex : ℕ,
      HalfCountEstimate (evolution.red tailIndex) ∧ HalfCountEstimate (evolution.blue tailIndex) ∧
        SparseCountEstimate (evolution.exceptional tailIndex) ∧
          OddResidueEstimate (evolution.red tailIndex) ∧ OddResidueEstimate (evolution.blue tailIndex)) :
    ConstructionStatement := by
  obtain ⟨principalTail, hprincipal⟩ := eventually_principal_permutable
  obtain ⟨exceptionalTail, hexceptional⟩ := eventually_exceptional_permutable
  let tailIndex := max principalTail exceptionalTail
  obtain ⟨hR, hB⟩ := hprincipal tailIndex (le_max_left _ _)
  have hE := hexceptional tailIndex (le_max_right _ _)
  obtain ⟨hhalfR, hhalfB, hsparse, hoddR, hoddB⟩ := hcounts tailIndex
  exact ⟨evolution.red tailIndex, evolution.blue tailIndex, evolution.exceptional tailIndex,
    evolution.positivePartition tailIndex, hR, hB, hE, hhalfR, hhalfB, hsparse, hoddR, hoddB⟩

end PhaseGrid

/-- The actual grid, timetable, transfers, and one common tail give the three-set construction. -/
theorem construction : ConstructionStatement :=
  PhaseGrid.construction_of_count_estimates PhaseGrid.evolution_count_estimates

/-- The red principal set has lower density one half. -/
theorem beta_lower_bound : (1 / 2 : ℝ) ≤ beta := beta_lower_bound_of_construction construction

end Erdos197Density

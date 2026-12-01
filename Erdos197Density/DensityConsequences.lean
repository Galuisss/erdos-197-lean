import Erdos197Density.Counting

namespace Erdos197Density

open Filter
open scoped Topology

theorem alpha_le_of_upperDensity_le {bound : ℝ}
    (hbound : ∀ S : Set ℕ, Permutable S → upperDensity S ≤ bound) : alpha ≤ bound := by
  apply csSup_le (s := {d : ℝ | ∃ S, Permutable S ∧ upperDensity S = d})
  · exact ⟨0, ∅, permutable_empty, upperDensity_empty⟩
  · rintro d ⟨S, hS, rfl⟩
    exact hbound S hS

theorem beta_le_of_lowerDensity_le {bound : ℝ}
    (hbound : ∀ S : Set ℕ, Permutable S → lowerDensity S ≤ bound) : beta ≤ bound := by
  apply csSup_le (s := {d : ℝ | ∃ S, Permutable S ∧ lowerDensity S = d})
  · exact ⟨0, ∅, permutable_empty, lowerDensity_empty⟩
  · rintro d ⟨S, hS, rfl⟩
    exact hbound S hS

theorem beta_ge_half_of_construction (h : ConstructionStatement) : (1 / 2 : ℝ) ≤ beta := by
  obtain ⟨R, B, E, _, hR, _, _, hhalfR, _⟩ := h
  rw [← hhalfR.lowerDensity]
  exact hR.lowerDensity_le_beta

/-- The strict missing-count statement along doubling scales yields the lower-density upper bound. -/
theorem lowerDensity_le_of_doubling_density (h : DoublingDensityStatement)
    {S : Set ℕ} (hS : Permutable S) : lowerDensity S ≤ 17 / 18 := by
  have hfreq := h S hS 1 (by norm_num)
  have hscale : ∀ k : ℕ, doublingScale 1 k = 2 ^ k := by
    intro k
    unfold doublingScale
    rw [one_mul]
    norm_cast
    exact Nat.floor_natCast (2 ^ k)
  simp only [hscale] at hfreq
  have hfreqRatio : ∃ᶠ k : ℕ in atTop, densityRatio S (2 ^ k) ≤ (17 / 18 : ℝ) := by
    apply hfreq.mono
    intro k hk
    have hpos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
    have hcount : (count S (2 ^ k) : ℝ) + (missingCount S 1 (2 ^ k) : ℝ) = (2 ^ k : ℕ) := by
      exact_mod_cast count_add_missingCount S (2 ^ k)
    apply (div_le_iff₀ hpos).mpr
    nlinarith only [hk, hcount]
  have hfreqX : ∃ᶠ X : ℕ in atTop, densityRatio S X ≤ (17 / 18 : ℝ) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)).frequently hfreqRatio
  exact liminf_le_of_frequently_le hfreqX (densityRatio_bddBelow S)

theorem beta_le_of_doubling_density (h : DoublingDensityStatement) : beta ≤ (17 / 18 : ℝ) :=
  beta_le_of_lowerDensity_le (fun _ hS => lowerDensity_le_of_doubling_density h hS)

end Erdos197Density

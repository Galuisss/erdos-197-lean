import Erdos197Density.SimultaneousCompactness
import Erdos197Density.ProfileCompactness

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

/-- Countably many supported profile sequences have one common bounded supported weak limit. -/
theorem exists_simultaneous_supported_profile_subsequence
    {ι : Type*} [Countable ι] (f : ι → ℕ → ℝ → ℝ)
    (hmeas : ∀ i n, Measurable (f i n))
    (hunit : ∀ i n t, 0 ≤ f i n t ∧ f i n t ≤ 1)
    (hsupport : ∀ i n t, t ∉ Set.Icc (0 : ℝ) 1 → f i n t = 0) :
    ∃ g : ι → ℝ → ℝ, (∀ i, Measurable (g i)) ∧
      (∀ i t, 0 ≤ g i t ∧ g i t ≤ 1) ∧
      (∀ i t, t ∉ Set.Icc (0 : ℝ) 1 → g i t = 0) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ i (s : Set ℝ), MeasurableSet s →
          Tendsto (fun n => ∫ t in s, f i (φ n) t ∂volume.restrict (Set.Icc (0 : ℝ) 2)) atTop
            (nhds (∫ t in s, g i t ∂volume.restrict (Set.Icc (0 : ℝ) 2))) := by
  let μ := volume.restrict (Set.Icc (0 : ℝ) 2)
  obtain ⟨g, hgmeas, hgunit, φ, hφ, hconv⟩ :=
    exists_simultaneous_bounded_profile_subsequence (μ := μ) f hmeas
      (fun i n => Eventually.of_forall (hunit i n))
  let bound : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ => 1)
  have hgbound : ∀ i, ∀ᵐ t ∂μ, g i t ≤ bound t := by
    intro i
    have hfint : ∀ n, Integrable (f i n) μ := by
      intro n
      apply Integrable.of_bound (hmeas i n).aestronglyMeasurable 1
      exact Eventually.of_forall fun t => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hunit i n t).1] using (hunit i n t).2
    have hgint : Integrable (g i) μ := by
      apply Integrable.of_bound (hgmeas i).aestronglyMeasurable 1
      filter_upwards [hgunit i] with t ht
      simpa only [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
    have hbint : Integrable bound μ := (integrable_const (1 : ℝ)).indicator measurableSet_Icc
    apply ae_le_of_setIntegral_convergence_with_error
      (hu := fun n => hfint (φ n)) hgint hbint
      (error := fun _ => 0) tendsto_const_nhds (hconv i)
    intro n
    exact Eventually.of_forall fun t => by
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · simpa only [bound, Set.indicator_of_mem ht, add_zero] using (hunit i (φ n) t).2
      · simp only [hsupport i (φ n) t ht, bound, Set.indicator_of_notMem ht, add_zero, le_refl]
  let g' : ι → ℝ → ℝ := fun i => (Set.Icc (0 : ℝ) 1).indicator (fun t => min 1 (max 0 (g i t)))
  have hgeq : ∀ i, g' i =ᵐ[μ] g i := by
    intro i
    filter_upwards [hgunit i, hgbound i] with t ht htbound
    by_cases hts : t ∈ Set.Icc (0 : ℝ) 1
    · simp only [g', Set.indicator_of_mem hts, max_eq_right ht.1, min_eq_right ht.2]
    · have htzero : g i t = 0 :=
        le_antisymm (by simpa only [bound, Set.indicator_of_notMem hts] using htbound) ht.1
      simp only [g', Set.indicator_of_notMem hts, htzero]
  refine ⟨g', ?_, ?_, ?_, φ, hφ, ?_⟩
  · intro i
    exact (measurable_const.min (measurable_const.max (hgmeas i))).indicator measurableSet_Icc
  · intro i t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · simp only [g', Set.indicator_of_mem ht]
      exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
    · simp only [g', Set.indicator_of_notMem ht]
      norm_num
  · intro i t ht
    exact Set.indicator_of_notMem ht _
  · intro i s hs
    rw [integral_congr_ae (ae_restrict_of_ae (hgeq i))]
    exact hconv i s hs

end Erdos197Density

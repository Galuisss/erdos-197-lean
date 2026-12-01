import Erdos197Density.CertificateCheck.Cover
import Erdos197Density.CertificateProfile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Erdos197Density.Certificates

open MeasureTheory

theorem bounded_profile_intervalIntegrable {f : ℝ → ℝ} (hmeas : Measurable f)
    (hunit : ∀ t, 0 ≤ f t ∧ f t ≤ 1) (a b : ℝ) : IntervalIntegrable f volume a b := by
  let : IsFiniteMeasure (volume.restrict (Set.uIcc a b)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (isCompact_uIcc : IsCompact (Set.uIcc a b)).measure_lt_top⟩
  apply IntegrableOn.intervalIntegrable
  apply Integrable.of_bound hmeas.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun t => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hunit t).1] using (hunit t).2

theorem dyadicValue_measurable {f : ℝ → ℝ} (hmeas : Measurable f) (level : ℕ) :
    Measurable (fun s => dyadicValue f s level) :=
  (hmeas.comp (measurable_id.div_const _)).div_const _

theorem dyadicValue_unit {f : ℝ → ℝ} (hunit : ∀ t, 0 ≤ f t ∧ f t ≤ 1) (s : ℝ) (level : ℕ) :
    0 ≤ dyadicValue f s level ∧ dyadicValue f s level ≤ 1 := by
  refine ⟨dyadicValue_nonneg (fun t => (hunit t).1) s level, ?_⟩
  apply (div_le_one (by positivity : (0 : ℝ) < 2 ^ level)).mpr
  exact (hunit _).2.trans (one_le_pow₀ (by norm_num))

/-- Each dyadic level integrates over its corresponding annulus in the unit interval. -/
theorem dyadicValue_integral (f : ℝ → ℝ) (level : ℕ) :
    (∫ s in (1 / 2 : ℝ)..1, dyadicValue f s level) =
      ∫ t in (1 / (2 : ℝ) ^ (level + 1))..(1 / (2 : ℝ) ^ level), f t := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := (1 / 2 : ℝ)) (b := 1) f
    (1 / (2 : ℝ) ^ level)
  have hcomp : (fun s => f ((1 / (2 : ℝ) ^ level) * s)) =
      (fun s => f (s / (2 : ℝ) ^ level)) := by
    funext s
    congr 1
    ring
  have hleft : (1 / (2 : ℝ) ^ level) * (1 / 2) = 1 / (2 : ℝ) ^ (level + 1) := by
    rw [pow_succ]
    field_simp
  rw [hcomp, hleft, mul_one, smul_eq_mul] at h
  unfold dyadicValue
  rw [intervalIntegral.integral_div]
  calc
    _ = (1 / (2 : ℝ) ^ level) * (∫ s in (1 / 2 : ℝ)..1, f (s / (2 : ℝ) ^ level)) := by ring
    _ = _ := h

/-- Finitely many dyadic levels cover the unit interval above the cutoff exactly. -/
theorem dyadicValue_sum_integral {f : ℝ → ℝ} (hmeas : Measurable f)
    (hunit : ∀ t, 0 ≤ f t ∧ f t ≤ 1) (levels : ℕ) :
    (∫ s in (1 / 2 : ℝ)..1, ∑ level ∈ Finset.range levels, dyadicValue f s level) =
      ∫ t in (1 / (2 : ℝ) ^ levels)..1, f t := by
  have hint : ∀ level ∈ Finset.range levels,
      IntervalIntegrable (fun s => dyadicValue f s level) volume (1 / 2) 1 :=
    fun level _ => bounded_profile_intervalIntegrable (dyadicValue_measurable hmeas level)
      (fun s => dyadicValue_unit hunit s level) _ _
  rw [intervalIntegral.integral_finsetSum hint]
  simp_rw [dyadicValue_integral]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun level => 1 / (2 : ℝ) ^ level) (n := levels)
    (fun level _ => bounded_profile_intervalIntegrable hmeas hunit _ _)
  have he : (∑ level ∈ Finset.range levels,
      ∫ t in (1 / (2 : ℝ) ^ (level + 1))..(1 / (2 : ℝ) ^ level), f t) =
      -(∑ level ∈ Finset.range levels,
        ∫ t in (1 / (2 : ℝ) ^ level)..(1 / (2 : ℝ) ^ (level + 1)), f t) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro level _
    exact intervalIntegral.integral_symm _ _
  rw [he, hsum]
  simp only [pow_zero, div_one]
  exact (intervalIntegral.integral_symm _ _).symm

/-- The unrepresented interval near zero costs exactly the certificate's dyadic tail budget. -/
theorem profileMass_le_dyadic_integral_tail {f : ℝ → ℝ} (hmeas : Measurable f)
    (hunit : ∀ t, 0 ≤ f t ∧ f t ≤ 1) (levels : ℕ) :
    profileMass f ≤
      2 * (∫ s in (1 / 2 : ℝ)..1, ∑ level ∈ Finset.range levels, dyadicValue f s level) +
        2 / (2 : ℝ) ^ levels := by
  let cutoff : ℝ := 1 / (2 : ℝ) ^ levels
  have hcutoff : 0 ≤ cutoff := by positivity
  have htail : (∫ t in (0 : ℝ)..cutoff, f t) ≤ cutoff := by
    have h := intervalIntegral.integral_mono_on hcutoff
      (bounded_profile_intervalIntegrable hmeas hunit 0 cutoff)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 cutoff)
      (fun t _ => (hunit t).2)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using h
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (bounded_profile_intervalIntegrable hmeas hunit 0 cutoff)
    (bounded_profile_intervalIntegrable hmeas hunit cutoff 1)
  rw [dyadicValue_sum_integral hmeas hunit]
  unfold profileMass
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  change 2 * (∫ t in (0 : ℝ)..1, f t) ≤ 2 * (∫ t in cutoff..1, f t) + 2 / (2 : ℝ) ^ levels
  dsimp [cutoff] at htail hsplit ⊢
  rw [show 2 / (2 : ℝ) ^ levels = 2 * (1 / (2 : ℝ) ^ levels) by ring]
  linarith only [htail, hsplit]

end Erdos197Density.Certificates

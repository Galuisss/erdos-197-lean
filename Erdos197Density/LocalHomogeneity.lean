import Erdos197Density.Homogeneity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

private theorem bounded_intervalIntegrable {g : ℝ → ℝ} (hmeas : Measurable g)
    (hunit : ∀ t, 0 ≤ g t ∧ g t ≤ 1) (a b : ℝ) : IntervalIntegrable g volume a b := by
  let : IsFiniteMeasure (volume.restrict (Set.uIcc a b)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (isCompact_uIcc : IsCompact (Set.uIcc a b)).measure_lt_top⟩
  apply IntegrableOn.intervalIntegrable
  apply Integrable.of_bound hmeas.aestronglyMeasurable 1
  exact Eventually.of_forall fun t => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hunit t).1] using (hunit t).2

private theorem primitive_derivatives_equal {g : ℝ → ℝ} {left right A B : ℝ}
    (hinv : LocallyTranslationInvariantOn g left right)
    (hint : ∀ a b, IntervalIntegrable g volume a b)
    (hA : A ∈ Set.Ioo left right) (hB : B ∈ Set.Ioo left right) (hAB : A ≤ B)
    (hderA : HasDerivAt (fun x => ∫ t in left..x, g t) (g A) A)
    (hderB : HasDerivAt (fun x => ∫ t in left..x, g t) (g B) B) : g B = g A := by
  let F : ℝ → ℝ := fun x => ∫ t in left..x, g t
  have hdiff : ∀ a b, F b - F a = ∫ t in a..b, g t := by
    intro a b
    have h := intervalIntegral.integral_add_adjacent_intervals (hint left a) (hint a b)
    dsimp [F]
    linarith
  have hevent : (fun t => F (B + t) - F (A + t)) =ᶠ[nhds 0] (fun _ => F B - F A) := by
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨min ((A - left) / 8) ((right - B) / 8),
      lt_min (div_pos (sub_pos.mpr hA.1) (by norm_num))
        (div_pos (sub_pos.mpr hB.2) (by norm_num)), ?_⟩
    intro t ht
    rw [Real.dist_eq, sub_zero] at ht
    have htA : |t| < (A - left) / 8 := ht.trans_le (min_le_left _ _)
    have htB : |t| < (right - B) / 8 := ht.trans_le (min_le_right _ _)
    obtain ⟨htA₁, htA₂⟩ := abs_lt.mp htA
    obtain ⟨htB₁, htB₂⟩ := abs_lt.mp htB
    change F (B + t) - F (A + t) = F B - F A
    rw [hdiff (A + t) (B + t), hdiff A B]
    rcases lt_trichotomy t 0 with htneg | rfl | htpos
    · have hshiftOrder : A + t ≤ B + t := by linarith
      have h := hinv (A + t) (B + t) (-t) (by linarith) (by linarith) hshiftOrder (by linarith)
      have hrestoreA : A + t + -t = A := by ring
      have hrestoreB : B + t + -t = B := by ring
      rw [hrestoreA, hrestoreB, integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hshiftOrder, ← intervalIntegral.integral_of_le hAB] at h
      exact h
    · simp
    · have hshiftOrder : A + t ≤ B + t := by linarith
      have h := hinv A B t htpos (by linarith) hAB (by linarith)
      rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hAB, ← intervalIntegral.integral_of_le hshiftOrder] at h
      exact h.symm
  have hFA : HasDerivAt F (g A) (A + 0) := by simpa only [add_zero] using hderA
  have hFB : HasDerivAt F (g B) (B + 0) := by simpa only [add_zero] using hderB
  have hder := (hFB.comp_const_add B 0).sub (hFA.comp_const_add A 0)
  have hzero := (hasDerivAt_const (0 : ℝ) (F B - F A)).congr_of_eventuallyEq hevent
  have heq := hder.unique hzero
  linarith

/-- Local invariance of interval masses forces a bounded measurable density to be constant almost everywhere. -/
theorem constantDensityOn_of_local_translation_invariance
    {g : ℝ → ℝ} {left right : ℝ} (hmeas : Measurable g)
    (hunit : ∀ t, 0 ≤ g t ∧ g t ≤ 1) (hlr : left < right)
    (hinv : LocallyTranslationInvariantOn g left right) : ConstantDensityOn g left right := by
  let F : ℝ → ℝ := fun x => ∫ t in left..x, g t
  have hint := bounded_intervalIntegrable hmeas hunit
  have hFTC : ∀ᵐ x ∂volume, x ∈ Set.Icc left right → HasDerivAt F (g x) x := by
    filter_upwards [(hint left right).ae_hasDerivAt_integral] with x hx hxin
    exact hx (by simpa only [Set.uIcc_of_le hlr.le] using hxin) left
      (by simp only [Set.uIcc_of_le hlr.le, Set.mem_Icc]; exact ⟨le_rfl, hlr.le⟩)
  have hFTCinside : ∀ᵐ x ∂volume.restrict (Set.Ioo left right), HasDerivAt F (g x) x := by
    filter_upwards [ae_restrict_of_ae hFTC, ae_restrict_mem measurableSet_Ioo] with x hx hxin
    exact hx ⟨hxin.1.le, hxin.2.le⟩
  have hnonzero : volume (Set.Ioo left right) ≠ 0 := by
    rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  obtain ⟨A, hA, hderA⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hnonzero hFTCinside
  refine ⟨g A, hunit A, ?_⟩
  have hleftNe : ∀ᵐ x ∂volume, x ≠ left := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using (measure_singleton left : volume {left} = 0)
  have hrightNe : ∀ᵐ x ∂volume, x ≠ right := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using (measure_singleton right : volume {right} = 0)
  filter_upwards [ae_restrict_of_ae hFTC, ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae hleftNe, ae_restrict_of_ae hrightNe] with B hderB hBin hBleft hBright
  have hB : B ∈ Set.Ioo left right :=
    ⟨lt_of_le_of_ne hBin.1 hBleft.symm, lt_of_le_of_ne hBin.2 hBright⟩
  rcases le_total A B with hAB | hBA
  · exact primitive_derivatives_equal hinv hint hA hB hAB hderA (hderB hBin)
  · exact (primitive_derivatives_equal hinv hint hB hA hBA (hderB hBin) hderA).symm

end Erdos197Density

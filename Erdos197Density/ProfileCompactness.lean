import Erdos197Density.WeakCompactness

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

/-- Bounded measurable profiles admit a subsequence converging on every measurable-set integral. -/
theorem exists_bounded_profile_subsequence
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] [IsSeparable μ]
    (f : ℕ → α → ℝ) (hmeas : ∀ n, Measurable (f n))
    (hunit : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x ∧ f n x ≤ 1) :
    ∃ g : α → ℝ, Measurable g ∧ (∀ᵐ x ∂μ, 0 ≤ g x ∧ g x ≤ 1) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ s : Set α, MeasurableSet s →
          Tendsto (fun n => ∫ x in s, f (φ n) x ∂μ) atTop (nhds (∫ x in s, g x ∂μ)) := by
  have hmem : ∀ n, MemLp (f n) 2 μ := by
    intro n
    apply MemLp.of_bound (hmeas n).aestronglyMeasurable 1
    filter_upwards [hunit n] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  let u : ℕ → Lp ℝ 2 μ := fun n => (hmem n).toLp (f n)
  have hu : ∀ n, ∀ᵐ x ∂μ, 0 ≤ u n x ∧ u n x ≤ 1 := by
    intro n
    filter_upwards [(hmem n).coeFn_toLp, hunit n] with x hx hxunit
    simpa only [u, hx] using hxunit
  obtain ⟨w, φ, hφ, hweak, hwunit⟩ := exists_unit_l2_weak_limit u hu
  refine ⟨w, (Lp.stronglyMeasurable w).measurable, hwunit, φ, hφ, ?_⟩
  intro s hs
  have he : ∀ n, (∫ x in s, u (φ n) x ∂μ) = ∫ x in s, f (φ n) x ∂μ := by
    intro n
    exact integral_congr_ae (ae_restrict_of_ae (hmem (φ n)).coeFn_toLp)
  simpa only [he] using
    tendsto_setIntegral_of_l2_weak_convergence hweak hs (measure_ne_top μ s)

end Erdos197Density

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

/-- Vanishing additive errors in pointwise upper bounds disappear under weak integral limits. -/
theorem ae_le_of_setIntegral_convergence_with_error
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {u : ℕ → α → ℝ} {g bound : α → ℝ} {error : ℕ → ℝ}
    (hu : ∀ n, Integrable (u n) μ) (hg : Integrable g μ) (hb : Integrable bound μ)
    (herror : Tendsto error atTop (nhds 0))
    (hconv : ∀ s : Set α, MeasurableSet s →
      Tendsto (fun n => ∫ x in s, u n x ∂μ) atTop (nhds (∫ x in s, g x ∂μ)))
    (hbound : ∀ n, ∀ᵐ x ∂μ, u n x ≤ bound x + error n) :
    ∀ᵐ x ∂μ, g x ≤ bound x := by
  apply ae_le_of_forall_setIntegral_le hg hb
  intro s hs _
  have hright : Tendsto (fun n => (∫ x in s, bound x ∂μ) + error n * μ.real s)
      atTop (nhds (∫ x in s, bound x ∂μ)) := by
    simpa using tendsto_const_nhds.add (herror.mul_const (μ.real s))
  apply le_of_tendsto_of_tendsto (hconv s hs) hright
  exact Eventually.of_forall fun n => by
    have hi := integral_mono_ae (μ := μ.restrict s) (hu n).integrableOn
      (hb.add (integrable_const (error n))).integrableOn (ae_restrict_of_ae (hbound n))
    simpa only [Pi.add_apply, integral_add hb.integrableOn (integrable_const (error n)),
      integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul, mul_comm] using hi

end Erdos197Density

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

/-- Profiles supported on `[0,1]` have a globally bounded supported weak limit. -/
theorem exists_supported_profile_subsequence
    (f : ℕ → ℝ → ℝ) (hmeas : ∀ n, Measurable (f n))
    (hunit : ∀ n x, 0 ≤ f n x ∧ f n x ≤ 1)
    (hsupport : ∀ n x, x ∉ Set.Icc (0 : ℝ) 1 → f n x = 0) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∀ x, x ∉ Set.Icc (0 : ℝ) 1 → g x = 0) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ s : Set ℝ, MeasurableSet s →
          Tendsto (fun n => ∫ x in s, f (φ n) x ∂volume.restrict (Set.Icc (0 : ℝ) 2)) atTop
            (nhds (∫ x in s, g x ∂volume.restrict (Set.Icc (0 : ℝ) 2))) := by
  let μ := volume.restrict (Set.Icc (0 : ℝ) 2)
  obtain ⟨g, hgmeas, hgunit, φ, hφ, hconv⟩ :=
    exists_bounded_profile_subsequence (μ := μ) f hmeas
      (fun n => Eventually.of_forall (hunit n))
  let bound : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ => 1)
  have hfint : ∀ n, Integrable (f n) μ := by
    intro n
    apply Integrable.of_bound (hmeas n).aestronglyMeasurable 1
    exact Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hunit n x).1] using (hunit n x).2
  have hgint : Integrable g μ := by
    apply Integrable.of_bound hgmeas.aestronglyMeasurable 1
    filter_upwards [hgunit] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  have hbint : Integrable bound μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  have hgbound : ∀ᵐ x ∂μ, g x ≤ bound x := by
    apply ae_le_of_setIntegral_convergence_with_error
      (hu := fun n => hfint (φ n)) hgint hbint
      (error := fun _ => 0) tendsto_const_nhds hconv
    intro n
    exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simpa only [bound, Set.indicator_of_mem hx, add_zero] using (hunit (φ n) x).2
      · simp only [hsupport (φ n) x hx, bound, Set.indicator_of_notMem hx, add_zero, le_refl]
  let g' : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun x => min 1 (max 0 (g x)))
  have hgeq : g' =ᵐ[μ] g := by
    filter_upwards [hgunit, hgbound] with x hx hxbound
    by_cases hxs : x ∈ Set.Icc (0 : ℝ) 1
    · simp only [g', Set.indicator_of_mem hxs, max_eq_right hx.1, min_eq_right hx.2]
    · have hxzero : g x = 0 := le_antisymm (by simpa only [bound, Set.indicator_of_notMem hxs] using hxbound) hx.1
      simp only [g', Set.indicator_of_notMem hxs, hxzero]
  refine ⟨g', ?_, ?_, ?_, φ, hφ, ?_⟩
  · exact (measurable_const.min (measurable_const.max hgmeas)).indicator measurableSet_Icc
  · intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp only [g', Set.indicator_of_mem hx]
      exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
    · simp only [g', Set.indicator_of_notMem hx]
      norm_num
  · intro x hx
    exact Set.indicator_of_notMem hx _
  · intro s hs
    rw [integral_congr_ae (ae_restrict_of_ae hgeq)]
    exact hconv s hs

end Erdos197Density

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

/-- Approximate coupled profile bounds with vanishing error produce an exact averaged profile. -/
theorem hasAveragedProfile_of_approximate_profiles
    (single joint : ℝ → ℝ) (lower : ℝ)
    (hsingleInt : IntegrableOn single (Set.Icc (0 : ℝ) 1))
    (hjointInt : IntegrableOn joint (Set.Icc (0 : ℝ) 1))
    (f : ℕ → ℝ → ℝ) (hmeas : ∀ n, Measurable (f n))
    (hunit : ∀ n x, 0 ≤ f n x ∧ f n x ≤ 1)
    (hsupport : ∀ n x, x ∉ Set.Icc (0 : ℝ) 1 → f n x = 0)
    (error : ℕ → ℝ) (herror : Tendsto error atTop (nhds 0))
    (hsingle : ∀ n, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), f n t ≤ single t)
    (hjoint : ∀ n, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      f n t + 2 * f n (2 * t) ≤ joint t / 2 + error n)
    (hmass : ∀ n, lower ≤ profileMass (f n)) : HasAveragedProfile single joint lower := by
  obtain ⟨g, hgmeas, hgunit, hgsupport, φ, hφ, hconv⟩ :=
    exists_supported_profile_subsequence f hmeas hunit hsupport
  have hsubset : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 2 :=
    Set.Icc_subset_Icc le_rfl (by norm_num)
  have hconv01 : ∀ s : Set ℝ, MeasurableSet s →
      Tendsto (fun n => ∫ t in s, f (φ n) t ∂volume.restrict (Set.Icc (0 : ℝ) 1)) atTop
        (nhds (∫ t in s, g t ∂volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    intro s hs
    have hsub : s ∩ Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 2 :=
      (Set.inter_subset_right).trans hsubset
    simpa only [Measure.restrict_restrict hs, Measure.restrict_restrict_of_subset hsub] using
      hconv (s ∩ Set.Icc (0 : ℝ) 1) (hs.inter measurableSet_Icc)
  have hconv02 : ∀ s : Set ℝ, MeasurableSet s → s ⊆ Set.Icc (0 : ℝ) 2 →
      Tendsto (fun n => ∫ t in s, f (φ n) t) atTop (nhds (∫ t in s, g t)) := by
    intro s hs hsub
    simpa only [Measure.restrict_restrict_of_subset hsub] using hconv s hs
  have hdouble01 : ∀ s : Set ℝ, MeasurableSet s →
      Tendsto (fun n => ∫ t in s, f (φ n) (2 * t) ∂volume.restrict (Set.Icc (0 : ℝ) 1)) atTop
        (nhds (∫ t in s, g (2 * t) ∂volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    intro s hs
    simpa only [Measure.restrict_restrict hs] using
      tendsto_setIntegral_double hconv02 (hs.inter measurableSet_Icc) Set.inter_subset_right
  have hfint : ∀ n, IntegrableOn (f n) (Set.Icc (0 : ℝ) 1) := by
    intro n
    apply Integrable.of_bound (hmeas n).aestronglyMeasurable 1
    exact Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hunit n x).1] using (hunit n x).2
  have hgint : IntegrableOn g (Set.Icc (0 : ℝ) 1) := by
    apply Integrable.of_bound hgmeas.aestronglyMeasurable 1
    exact Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hgunit x).1] using (hgunit x).2
  have hfdint : ∀ n, IntegrableOn (fun t => f n (2 * t)) (Set.Icc (0 : ℝ) 1) := by
    intro n
    apply Integrable.of_bound ((hmeas n).comp (measurable_const.mul measurable_id)).aestronglyMeasurable 1
    exact Eventually.of_forall fun x => by
      simpa only [Function.comp_apply, Pi.mul_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg (hunit n (2 * x)).1] using (hunit n (2 * x)).2
  have hgdint : IntegrableOn (fun t => g (2 * t)) (Set.Icc (0 : ℝ) 1) := by
    apply Integrable.of_bound (hgmeas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable 1
    exact Eventually.of_forall fun x => by
      simpa only [Function.comp_apply, Pi.mul_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg (hgunit (2 * x)).1] using (hgunit (2 * x)).2
  have hgsingle : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), g t ≤ single t := by
    apply ae_le_of_setIntegral_convergence_with_error
      (hu := fun n => hfint (φ n)) hgint hsingleInt
      (error := fun _ => 0) tendsto_const_nhds hconv01
    intro n
    simpa only [add_zero] using hsingle (φ n)
  have hgjoint : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      g t + 2 * g (2 * t) ≤ joint t / 2 := by
    apply ae_le_of_setIntegral_convergence_with_error
      (hu := fun n => (hfint (φ n)).add ((hfdint (φ n)).const_mul 2))
      (hgint.add (hgdint.const_mul 2)) (hjointInt.div_const 2)
      (herror.comp hφ.tendsto_atTop) ?_ (fun n => hjoint (φ n))
    intro s hs
    simpa only [Pi.add_apply, integral_add (hfint (φ _)).integrableOn ((hfdint (φ _)).const_mul 2).integrableOn,
      integral_add hgint.integrableOn (hgdint.const_mul 2).integrableOn, integral_const_mul] using
      (hconv01 s hs).add ((hdouble01 s hs).const_mul 2)
  refine ⟨g, ⟨hgmeas, fun t => (hgunit t).1, fun t => (hgunit t).2,
    hgsupport, hgsingle, hgjoint⟩, ?_⟩
  have hmassconv : Tendsto (fun n => profileMass (f (φ n))) atTop (nhds (profileMass g)) := by
    simpa only [profileMass, Measure.restrict_univ] using
      (hconv01 Set.univ MeasurableSet.univ).const_mul 2
  exact ge_of_tendsto hmassconv (Eventually.of_forall fun n => hmass (φ n))

end Erdos197Density

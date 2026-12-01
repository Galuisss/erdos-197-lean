import Erdos197Density.WeakCompactness

namespace Erdos197Density

open Filter
open scoped Topology

/-- A countable family of bounded Hilbert-space sequences has a common weakly convergent subsequence. -/
theorem exists_simultaneous_weakly_convergent_subsequence
    {ι E : Type*} [Countable ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (u : ι → ℕ → E) (R : ℝ) (hR : ∀ i n, ‖u i n‖ ≤ R) :
    ∃ w : ι → E, (∀ i, ‖w i‖ ≤ R) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i v, Tendsto (fun n => inner ℝ (u i (φ n)) v) atTop (nhds (inner ℝ (w i) v)) := by
  let dual := InnerProductSpace.toDual ℝ E
  let ball : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R
  have hbcompact : IsCompact ball := WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := E) 0 R
  let : CompactSpace ball := isCompact_iff_compactSpace.mp hbcompact
  let : TopologicalSpace.MetrizableSpace ball := WeakDual.metrizable_of_isCompact ℝ E ball hbcompact
  let U : ℕ → ι → ball := fun n i => ⟨StrongDual.toWeakDual (dual (u i n)), by
    change dist (dual (u i n)) 0 ≤ R
    simpa only [dist_zero_right, dual.norm_map] using hR i n⟩
  obtain ⟨w', φ, hφ, hlim⟩ := SeqCompactSpace.tendsto_subseq U
  let w : ι → E := fun i => dual.symm (WeakDual.toStrongDual (w' i).val)
  refine ⟨w, ?_, φ, hφ, ?_⟩
  · intro i
    have hn : ‖WeakDual.toStrongDual (w' i).val‖ ≤ R := by
      simpa only [ball, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using (w' i).property
    simpa only [w, dual.symm.norm_map] using hn
  · intro i v
    have heval : Continuous (fun x : (ι → ball) => ((x i).val : WeakDual ℝ E) v) :=
      (WeakDual.eval_continuous v).comp (continuous_subtype_val.comp (continuous_apply i))
    have hv := (heval.tendsto w').comp hlim
    simpa only [Function.comp_def, U, StrongDual.toWeakDual_apply,
      InnerProductSpace.toDual_apply_apply, w, dual,
      InnerProductSpace.toDual_symm_apply, WeakDual.toStrongDual_apply] using hv

end Erdos197Density

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

/-- One subsequence gives all measurable-set integral limits for a countable family of bounded profiles. -/
theorem exists_simultaneous_bounded_profile_subsequence
    {ι α : Type*} [Countable ι] [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [IsSeparable μ]
    (f : ι → ℕ → α → ℝ) (hmeas : ∀ i n, Measurable (f i n))
    (hunit : ∀ i n, ∀ᵐ x ∂μ, 0 ≤ f i n x ∧ f i n x ≤ 1) :
    ∃ g : ι → α → ℝ, (∀ i, Measurable (g i)) ∧
      (∀ i, ∀ᵐ x ∂μ, 0 ≤ g i x ∧ g i x ≤ 1) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ i (s : Set α), MeasurableSet s →
          Tendsto (fun n => ∫ x in s, f i (φ n) x ∂μ) atTop (nhds (∫ x in s, g i x ∂μ)) := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hmem : ∀ i n, MemLp (f i n) 2 μ := by
    intro i n
    apply MemLp.of_bound (hmeas i n).aestronglyMeasurable 1
    filter_upwards [hunit i n] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  let u : ι → ℕ → Lp ℝ 2 μ := fun i n => (hmem i n).toLp (f i n)
  have hu : ∀ i n, ∀ᵐ x ∂μ, 0 ≤ u i n x ∧ u i n x ≤ 1 := by
    intro i n
    filter_upwards [(hmem i n).coeFn_toLp, hunit i n] with x hx hxunit
    simpa only [u, hx] using hxunit
  let R : ℝ := (measureUnivNNReal μ : ℝ) ^ (2 : ENNReal).toReal⁻¹
  have hR : ∀ i n, ‖u i n‖ ≤ R := by
    intro i n
    have hn := Lp.norm_le_of_ae_bound (f := u i n) (C := (1 : ℝ)) (by norm_num) ?_
    · simpa only [mul_one] using hn
    · filter_upwards [hu i n] with x hx
      simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  obtain ⟨w, _, φ, hφ, hweak⟩ := exists_simultaneous_weakly_convergent_subsequence u R hR
  refine ⟨fun i => w i, fun i => (Lp.stronglyMeasurable (w i)).measurable, ?_, φ, hφ, ?_⟩
  · intro i
    have hnonneg := l2_weak_limit_ge (hweak i) (integrable_const (0 : ℝ))
      (fun n => (hu i (φ n)).mono fun _ hx => hx.1)
    have hleone := l2_weak_limit_le (hweak i) (integrable_const (1 : ℝ))
      (fun n => (hu i (φ n)).mono fun _ hx => hx.2)
    exact hnonneg.and hleone
  · intro i s hs
    have he : ∀ n, (∫ x in s, u i (φ n) x ∂μ) = ∫ x in s, f i (φ n) x ∂μ := by
      intro n
      exact integral_congr_ae (ae_restrict_of_ae (hmem i (φ n)).coeFn_toLp)
    simpa only [he] using
      tendsto_setIntegral_of_l2_weak_convergence (hweak i) hs (measure_ne_top μ s)

end Erdos197Density

import Erdos197Density.Profile
import Mathlib.MeasureTheory.Measure.SeparableMeasure

namespace Erdos197Density

open Filter
open scoped Topology

/-- A bounded sequence in a separable real Hilbert space admits a weakly convergent subsequence. -/
theorem exists_weakly_convergent_subsequence
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (u : ℕ → E) (R : ℝ) (hR : ∀ n, ‖u n‖ ≤ R) :
    ∃ w : E, ‖w‖ ≤ R ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ v : E, Tendsto (fun n => inner ℝ (u (φ n)) v) atTop (nhds (inner ℝ w v)) := by
  let dual := InnerProductSpace.toDual ℝ E
  let U : ℕ → WeakDual ℝ E := fun n => StrongDual.toWeakDual (dual (u n))
  have hU : ∀ n, U n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R := by
    intro n
    change dist (WeakDual.toStrongDual (U n)) 0 ≤ R
    simpa only [U, StrongDual.toStrongDual_toWeakDual, dist_zero_right, dual.norm_map] using hR n
  obtain ⟨w', hw', φ, hφ, hlim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ E 0 R) hU
  let w : E := dual.symm (WeakDual.toStrongDual w')
  refine ⟨w, ?_, φ, hφ, ?_⟩
  · have hn : ‖WeakDual.toStrongDual w'‖ ≤ R := by
      simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hw'
    simpa only [w, dual.symm.norm_map] using hn
  · intro v
    have hv := (WeakDual.eval_continuous v).tendsto w' |>.comp hlim
    simpa only [Function.comp_def, U, StrongDual.toWeakDual_apply,
      InnerProductSpace.toDual_apply_apply, w, dual,
      InnerProductSpace.toDual_symm_apply, WeakDual.toStrongDual_apply] using hv

end Erdos197Density

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

/-- Weak convergence in real L² preserves integrals against every set of finite measure. -/
theorem tendsto_setIntegral_of_l2_weak_convergence
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : ℕ → Lp ℝ 2 μ} {w : Lp ℝ 2 μ}
    (hweak : ∀ v : Lp ℝ 2 μ,
      Tendsto (fun n => inner ℝ (u n) v) atTop (nhds (inner ℝ w v)))
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) :
    Tendsto (fun n => ∫ x in s, u n x ∂μ) atTop (nhds (∫ x in s, w x ∂μ)) := by
  have he : ∀ v : Lp ℝ 2 μ,
      inner ℝ v (indicatorConstLp 2 hs hμs (1 : ℝ)) = ∫ x in s, v x ∂μ := by
    intro v
    rw [real_inner_comm, L2.inner_indicatorConstLp_one]
  simpa only [he] using hweak (indicatorConstLp 2 hs hμs (1 : ℝ))

/-- Fixed almost-everywhere upper bounds pass to weak L² limits. -/
theorem l2_weak_limit_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {u : ℕ → Lp ℝ 2 μ} {w : Lp ℝ 2 μ} {g : α → ℝ}
    (hweak : ∀ v : Lp ℝ 2 μ,
      Tendsto (fun n => inner ℝ (u n) v) atTop (nhds (inner ℝ w v)))
    (hg : Integrable g μ) (hbound : ∀ n, ∀ᵐ x ∂μ, u n x ≤ g x) :
    ∀ᵐ x ∂μ, w x ≤ g x := by
  apply ae_le_of_forall_setIntegral_le ((Lp.memLp w).integrable (by norm_num)) hg
  intro s hs hμs
  apply le_of_tendsto (tendsto_setIntegral_of_l2_weak_convergence hweak hs hμs.ne)
  exact Eventually.of_forall fun n =>
    setIntegral_mono_ae_restrict ((Lp.memLp (u n)).integrable (by norm_num)).integrableOn
      hg.integrableOn (ae_restrict_of_ae (hbound n))

/-- The change of variables used to pass a doubled profile through integral tests. -/
theorem integral_double (f : ℝ → ℝ) :
    2 * (∫ t in Set.Icc (0 : ℝ) 1, f (2 * t)) =
      ∫ t in Set.Icc (0 : ℝ) 2, f t := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f (2 : ℝ)
  simpa only [smul_eq_mul, mul_zero, mul_one,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    ← integral_Icc_eq_integral_Ioc] using h

theorem integral_double_mul_test (f test : ℝ → ℝ) :
    2 * (∫ t in Set.Icc (0 : ℝ) 1, f (2 * t) * test t) =
      ∫ t in Set.Icc (0 : ℝ) 2, f t * test (t / 2) := by
  simpa [mul_comm] using
    integral_double (fun t => f t * test (t / 2))

end Erdos197Density

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

/-- Fixed almost-everywhere lower bounds pass to weak L² limits. -/
theorem l2_weak_limit_ge
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {u : ℕ → Lp ℝ 2 μ} {w : Lp ℝ 2 μ} {g : α → ℝ}
    (hweak : ∀ v : Lp ℝ 2 μ,
      Tendsto (fun n => inner ℝ (u n) v) atTop (nhds (inner ℝ w v)))
    (hg : Integrable g μ) (hbound : ∀ n, ∀ᵐ x ∂μ, g x ≤ u n x) :
    ∀ᵐ x ∂μ, g x ≤ w x := by
  apply ae_le_of_forall_setIntegral_le hg ((Lp.memLp w).integrable (by norm_num))
  intro s hs hμs
  apply ge_of_tendsto (tendsto_setIntegral_of_l2_weak_convergence hweak hs hμs.ne)
  exact Eventually.of_forall fun n =>
    setIntegral_mono_ae_restrict hg.integrableOn
      ((Lp.memLp (u n)).integrable (by norm_num)).integrableOn
      (ae_restrict_of_ae (hbound n))

/-- Uniformly bounded unit profiles have a weak L² limit retaining their range. -/
theorem exists_unit_l2_weak_limit
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] [IsSeparable μ]
    (u : ℕ → Lp ℝ 2 μ) (hunit : ∀ n, ∀ᵐ x ∂μ, 0 ≤ u n x ∧ u n x ≤ 1) :
    ∃ w : Lp ℝ 2 μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ v : Lp ℝ 2 μ,
        Tendsto (fun n => inner ℝ (u (φ n)) v) atTop (nhds (inner ℝ w v))) ∧
      (∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ 1) := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let R : ℝ := (measureUnivNNReal μ : ℝ) ^ (2 : ENNReal).toReal⁻¹
  have hR : ∀ n, ‖u n‖ ≤ R := by
    intro n
    have hn := Lp.norm_le_of_ae_bound (f := u n) (C := (1 : ℝ)) (by norm_num) ?_
    · simpa only [mul_one] using hn
    · filter_upwards [hunit n] with x hx
      simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  obtain ⟨w, _, φ, hφ, hlim⟩ := exists_weakly_convergent_subsequence u R hR
  refine ⟨w, φ, hφ, hlim, ?_⟩
  have hnonneg := l2_weak_limit_ge hlim (integrable_const (0 : ℝ))
    (fun n => (hunit (φ n)).mono fun _ hx => hx.1)
  have hleone := l2_weak_limit_le hlim (integrable_const (1 : ℝ))
    (fun n => (hunit (φ n)).mono fun _ hx => hx.2)
  exact hnonneg.and hleone

end Erdos197Density

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

/-- Dilation of a measurable-set integral, including its Jacobian. -/
theorem setIntegral_double_image (f : ℝ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    2 * (∫ t in s, f (2 * t)) = ∫ t in (fun x : ℝ => 2 * x) '' s, f t := by
  have hinj : Function.Injective (fun x : ℝ => 2 * x) := mul_right_injective₀ (by norm_num)
  have himage : MeasurableSet ((fun x : ℝ => 2 * x) '' s) :=
    (measurableEmbedding_mulLeft₀ (by norm_num : (2 : ℝ) ≠ 0)).measurableSet_image.mpr hs
  have h := Measure.integral_comp_mul_left
    (((fun x : ℝ => 2 * x) '' s).indicator f) (2 : ℝ)
  simp only [Set.indicator_image hinj, integral_indicator hs, integral_indicator himage,
    Function.comp_def, smul_eq_mul] at h
  norm_num at h
  linarith

/-- Convergence of measurable-set integrals on `[0,2]` also controls doubled tests on `[0,1]`. -/
theorem tendsto_setIntegral_double
    {u : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hconv : ∀ s : Set ℝ, MeasurableSet s → s ⊆ Set.Icc 0 2 →
      Tendsto (fun n => ∫ t in s, u n t) atTop (nhds (∫ t in s, g t)))
    {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Set.Icc 0 1) :
    Tendsto (fun n => ∫ t in s, u n (2 * t)) atTop (nhds (∫ t in s, g (2 * t))) := by
  let image := (fun x : ℝ => 2 * x) '' s
  have himage : MeasurableSet image :=
    (measurableEmbedding_mulLeft₀ (by norm_num : (2 : ℝ) ≠ 0)).measurableSet_image.mpr hs
  have himagesub : image ⊆ Set.Icc 0 2 := by
    rintro t ⟨x, hx, rfl⟩
    have hx' := hsub hx
    constructor <;> linarith [hx'.1, hx'.2]
  have he : ∀ f : ℝ → ℝ, (∫ t in s, f (2 * t)) = (1 / 2 : ℝ) * ∫ t in image, f t := by
    intro f
    have h := setIntegral_double_image f hs
    change 2 * (∫ t in s, f (2 * t)) = ∫ t in image, f t at h
    linarith
  simpa only [← he] using (hconv image himage himagesub).const_mul (1 / 2 : ℝ)

end Erdos197Density

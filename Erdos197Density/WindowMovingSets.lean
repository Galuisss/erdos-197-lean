import Erdos197Density.WindowProductLimits

/-! Moving sets with null boundary under bounded profile integrals. -/

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

theorem bounded_profile_moving_set_limit {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : ℕ → Ω → ℝ) (hf : ∀ n, Measurable (f n))
    (hunit : ∀ n x, 0 ≤ f n x ∧ f n x ≤ 1)
    (R : ℕ → Ω → Ω) (hR : ∀ n, Measurable (R n))
    (hRlim : ∀ᵐ x ∂μ, Tendsto (fun n => R n x) atTop (nhds x))
    (E : Set Ω) (hE : MeasurableSet E) (hboundary : μ (frontier E) = 0) (mass : ℝ)
    (hlim : Tendsto (fun n => ∫ x in E, f n x ∂μ) atTop (nhds mass)) :
    Tendsto (fun n => ∫ x in (R n) ⁻¹' E, f n x ∂μ) atTop (nhds mass) := by
  classical
  let δ := fun n x => (E.indicator (fun _ => (1 : ℝ)) (R n x) -
    E.indicator (fun _ => (1 : ℝ)) x) * f n x
  have hnorm : ∀ n x, ‖f n x‖ ≤ 1 := fun n x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hunit n x).1] using (hunit n x).2
  have hint : ∀ n, Integrable (f n) μ := fun n =>
    Integrable.of_bound (hf n).aestronglyMeasurable 1 (Eventually.of_forall (hnorm n))
  have hδmeas : ∀ n, Measurable (δ n) := fun n =>
    (((measurable_const.indicator hE).comp (hR n)).sub (measurable_const.indicator hE)).mul (hf n)
  have hδbound : ∀ n x, ‖δ n x‖ ≤ 1 := by
    intro n x
    by_cases h₀ : R n x ∈ E
    · by_cases h₁ : x ∈ E
      · simp [δ, h₀, h₁]
      · simpa [δ, h₀, h₁, Real.norm_eq_abs] using hnorm n x
    · by_cases h₁ : x ∈ E
      · simpa [δ, h₀, h₁, Real.norm_eq_abs] using hnorm n x
      · simp [δ, h₀, h₁]
  have hδlim : ∀ᵐ x ∂μ, Tendsto (fun n => δ n x) atTop (nhds 0) := by
    filter_upwards [hRlim, measure_eq_zero_iff_ae_notMem.mp hboundary] with x hx hxb
    have hxint : x ∈ interior E ∪ interior Eᶜ := by
      rw [← compl_frontier_eq_union_interior]
      exact hxb
    have heq : ∀ᶠ n in atTop, δ n x = 0 := by
      rcases hxint with hxin | hxout
      · have hn : ∀ᶠ n in atTop, R n x ∈ E :=
          hx.eventually (mem_of_superset (isOpen_interior.mem_nhds hxin) interior_subset)
        have hxE := interior_subset hxin
        filter_upwards [hn] with n hn
        simp [δ, hn, hxE]
      · have hn : ∀ᶠ n in atTop, R n x ∈ Eᶜ :=
          hx.eventually (mem_of_superset (isOpen_interior.mem_nhds hxout) interior_subset)
        have hxE : x ∉ E := interior_subset hxout
        filter_upwards [hn] with n hn
        have hnE : R n x ∉ E := hn
        simp [δ, hnE, hxE]
    have heq' : (fun n => δ n x) =ᶠ[atTop] (fun _ => 0) := heq
    exact tendsto_const_nhds.congr' heq'.symm
  have hδint := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (hδmeas n).aestronglyMeasurable) (integrable_const (1 : ℝ))
    (fun n => Eventually.of_forall (hδbound n)) hδlim
  have heqδ : ∀ n, (∫ x, δ n x ∂μ) =
      (∫ x in (R n) ⁻¹' E, f n x ∂μ) - ∫ x in E, f n x ∂μ := by
    intro n
    have heq : δ n = fun x => ((R n) ⁻¹' E).indicator (f n) x - E.indicator (f n) x := by
      funext x
      by_cases h₀ : R n x ∈ E <;> by_cases h₁ : x ∈ E <;> simp [δ, h₀, h₁]
    rw [heq, integral_sub ((hint n).indicator (hE.preimage (hR n))) ((hint n).indicator hE),
      integral_indicator (hE.preimage (hR n)), integral_indicator hE]
  have heq : (fun n => (∫ x in E, f n x ∂μ) + ∫ x, δ n x ∂μ) =
      (fun n => ∫ x in (R n) ⁻¹' E, f n x ∂μ) := by
    funext n
    rw [heqδ]
    ring
  simpa only [heq, integral_zero, add_zero] using hlim.add hδint

end Erdos197Density

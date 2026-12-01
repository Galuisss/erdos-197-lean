import Erdos197Density.Basic

/-! Setwise convergence for products of uniformly bounded profiles. -/

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

theorem bounded_product_profile_limit {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : ℕ → α → ℝ) (g : ℕ → β → ℝ)
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (hfu : ∀ n x, 0 ≤ f n x ∧ f n x ≤ 1) (hgu : ∀ n y, 0 ≤ g n y ∧ g n y ≤ 1)
    (a b : ℝ)
    (hflim : ∀ s : Set α, MeasurableSet s →
      Tendsto (fun n => ∫ x in s, f n x ∂μ) atTop (nhds (a * μ.real s)))
    (hglim : ∀ t : Set β, MeasurableSet t →
      Tendsto (fun n => ∫ y in t, g n y ∂ν) atTop (nhds (b * ν.real t))) :
    ∀ E : Set (α × β), MeasurableSet E →
      Tendsto (fun n => ∫ z in E, f n z.1 * g n z.2 ∂μ.prod ν)
        atTop (nhds ((a * b) * (μ.prod ν).real E)) := by
  have hunit : ∀ n (z : α × β), 0 ≤ f n z.1 * g n z.2 ∧ f n z.1 * g n z.2 ≤ 1 := by
    intro n z
    exact ⟨mul_nonneg (hfu n z.1).1 (hgu n z.2).1,
      (mul_le_mul_of_nonneg_right (hfu n z.1).2 (hgu n z.2).1).trans
        (by simpa only [one_mul] using (hgu n z.2).2)⟩
  have hnorm : ∀ n (z : α × β), ‖f n z.1 * g n z.2‖ ≤ 1 := fun n z => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hunit n z).1] using (hunit n z).2
  have hint : ∀ n, Integrable (fun z : α × β => f n z.1 * g n z.2) (μ.prod ν) := by
    intro n
    exact Integrable.of_bound (((hf n).comp measurable_fst).mul ((hg n).comp measurable_snd)).aestronglyMeasurable
      1 (Eventually.of_forall (hnorm n))
  have hrect : ∀ (s : Set α) (t : Set β), MeasurableSet s → MeasurableSet t →
      Tendsto (fun n => ∫ z in s ×ˢ t, f n z.1 * g n z.2 ∂μ.prod ν)
        atTop (nhds ((a * b) * (μ.prod ν).real (s ×ˢ t))) := by
    intro s t hs ht
    have hl := (hflim s hs).mul (hglim t ht)
    have he : (a * μ.real s) * (b * ν.real t) = (a * b) * (μ.prod ν).real (s ×ˢ t) := by
      rw [measureReal_prod_prod]
      ring
    simpa only [setIntegral_prod_mul, he] using hl
  have hfull : Tendsto (fun n => ∫ z in Set.univ, f n z.1 * g n z.2 ∂μ.prod ν)
      atTop (nhds ((a * b) * (μ.prod ν).real Set.univ)) := by
    simpa only [Set.univ_prod_univ] using hrect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
  refine MeasurableSpace.induction_on_inter generateFrom_prod.symm
    isPiSystem_prod ?_ ?_ ?_ ?_
  · simp
  · rintro - ⟨s, hs, t, ht, rfl⟩
    exact hrect s t hs ht
  · intro E hE hlim
    have heq : ∀ n, (∫ z in Eᶜ, f n z.1 * g n z.2 ∂μ.prod ν) =
        (∫ z in Set.univ, f n z.1 * g n z.2 ∂μ.prod ν) -
          ∫ z in E, f n z.1 * g n z.2 ∂μ.prod ν := fun n => by
      simpa only [setIntegral_univ] using setIntegral_compl hE (hint n)
    have hmass : (a * b) * (μ.prod ν).real Set.univ - (a * b) * (μ.prod ν).real E =
        (a * b) * (μ.prod ν).real Eᶜ := by
      rw [measureReal_compl hE]
      ring
    simpa only [heq, hmass] using hfull.sub hlim
  · intro E hdisj hmeas hlim
    have hmass : HasSum (fun j => (μ.prod ν).real (E j)) ((μ.prod ν).real (⋃ j, E j)) := by
      simpa only [setIntegral_one_eq_measureReal] using
        hasSum_integral_iUnion hmeas hdisj (integrable_const (1 : ℝ)).integrableOn
    have hbound : ∀ n j, ‖∫ z in E j, f n z.1 * g n z.2 ∂μ.prod ν‖ ≤ (μ.prod ν).real (E j) := by
      intro n j
      simpa only [one_mul] using norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
        (fun z _ => hnorm n z)
    have hl := tendsto_tsum_of_dominated_convergence hmass.summable hlim
      (Eventually.of_forall hbound)
    have heq : ∀ n, (∑' j, ∫ z in E j, f n z.1 * g n z.2 ∂μ.prod ν) =
        ∫ z in ⋃ j, E j, f n z.1 * g n z.2 ∂μ.prod ν :=
      fun n => (integral_iUnion hmeas hdisj (hint n).integrableOn).symm
    have htarget : (∑' j, (a * b) * (μ.prod ν).real (E j)) =
        (a * b) * (μ.prod ν).real (⋃ j, E j) := (hmass.mul_left (a * b)).tsum_eq
    simpa only [heq, htarget] using hl

end Erdos197Density

import Erdos197Density.ProfileCompactness

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

/-- A dominated sequence of sampled envelopes passes to an upper bound on a weak profile limit. -/
theorem ae_le_of_setIntegral_convergence_with_envelopes
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f upper : ℕ → α → ℝ} {g bound domination : α → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ) (hb : Integrable bound μ)
    (hupperMeas : ∀ n, AEStronglyMeasurable (upper n) μ)
    (hdom : Integrable domination μ)
    (hupperDom : ∀ n, ∀ᵐ x ∂μ, ‖upper n x‖ ≤ domination x)
    (hupperLim : ∀ᵐ x ∂μ, Tendsto (fun n => upper n x) atTop (nhds (bound x)))
    (hconv : ∀ s : Set α, MeasurableSet s → μ s < ⊤ →
      Tendsto (fun n => ∫ x in s, f n x ∂μ) atTop (nhds (∫ x in s, g x ∂μ)))
    (hbound : ∀ n, ∀ᵐ x ∂μ, f n x ≤ upper n x) :
    ∀ᵐ x ∂μ, g x ≤ bound x := by
  apply ae_le_of_forall_setIntegral_le hg hb
  intro s hs hμs
  have hright := tendsto_integral_of_dominated_convergence (μ := μ.restrict s) domination
    (fun n => (hupperMeas n).restrict) hdom.integrableOn
    (fun n => ae_restrict_of_ae (hupperDom n)) (ae_restrict_of_ae hupperLim)
  apply le_of_tendsto_of_tendsto (hconv s hs hμs) hright
  exact Eventually.of_forall fun n =>
    integral_mono_ae (hf n).integrableOn
      (hdom.mono' (hupperMeas n) (hupperDom n)).integrableOn
      (ae_restrict_of_ae (hbound n))

end Erdos197Density

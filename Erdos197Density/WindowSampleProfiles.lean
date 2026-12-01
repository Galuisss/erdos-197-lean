import Erdos197Density.WindowJointCells

/-! Marked and unmarked factors for progression sample moments. -/

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

noncomputable section

def sampleMark {ratio : ℝ} {i : ℕ} (w : AnchoredWindow ratio i) (marked : Bool) (n : ℕ) : ℝ :=
  if marked then w.mark n else 1

def sampleProfile {ratio : ℝ} {i : ℕ} (w : AnchoredWindow ratio i) (marked : Bool)
    (q r : ℕ) (t : ℝ) : ℝ := if marked then w.residueProfile q r t else 1

def sampleMean (marked : Bool) : ℝ := if marked then 1 / 2 else 1

theorem sampleMark_unit {ratio : ℝ} {i : ℕ} (w : AnchoredWindow ratio i) (marked : Bool) (n : ℕ) :
    0 ≤ sampleMark w marked n ∧ sampleMark w marked n ≤ 1 := by
  cases marked
  · norm_num [sampleMark]
  · exact w.mark_unit n

theorem sampleProfile_unit {ratio : ℝ} {i : ℕ} (w : AnchoredWindow ratio i)
    (marked : Bool) (q r : ℕ) (t : ℝ) :
    0 ≤ sampleProfile w marked q r t ∧ sampleProfile w marked q r t ≤ 1 := by
  cases marked
  · norm_num [sampleProfile]
  · exact w.residueProfile_unit q r t

theorem sampleProfile_measurable {ratio : ℝ} {i : ℕ} (w : AnchoredWindow ratio i)
    (marked : Bool) (q r : ℕ) : Measurable (sampleProfile w marked q r) := by
  cases marked
  · exact measurable_const
  · exact w.residueProfile_measurable q r

theorem sampleProfile_grid {ratio : ℝ} {i : ℕ} (w : AnchoredWindow ratio i)
    (marked : Bool) (q r : ℕ) (t : ℝ) :
    sampleProfile w marked q r t = sampleMark w marked (q * gridIndex w.scale q t + r) := by
  cases marked <;> rfl

theorem HalfResidueProfileLimits.sample_product {ratio : ℝ} {w : NearFullWindows ratio}
    {φ : ℕ → ℕ} (h : HalfResidueProfileLimits w φ) (q : ℕ) (r : Fin q)
    (marked₁ marked₂ : Bool) (E : Set (ℝ × ℝ)) (hE : MeasurableSet E) :
    Tendsto (fun n => ∫ z in E,
      sampleProfile (w (φ n)) marked₁ q r z.1 * sampleProfile (w (φ n)) marked₂ q r z.2
      ∂(volume.restrict (Set.Icc 1 ratio)).prod (volume.restrict (Set.Icc 1 ratio))) atTop
      (nhds (sampleMean marked₁ * sampleMean marked₂ *
        ((volume.restrict (Set.Icc 1 ratio)).prod (volume.restrict (Set.Icc 1 ratio))).real E)) := by
  have hlim : ∀ marked (s : Set ℝ), MeasurableSet s →
      Tendsto (fun n => ∫ t in s, sampleProfile (w (φ n)) marked q r t
        ∂volume.restrict (Set.Icc 1 ratio)) atTop
        (nhds (sampleMean marked * (volume.restrict (Set.Icc 1 ratio)).real s)) := by
    intro marked s hs
    cases marked
    · simpa only [sampleProfile, sampleMean, Bool.false_eq_true, ite_false, setIntegral_one_eq_measureReal,
        one_mul] using tendsto_const_nhds
    · simpa [sampleProfile, sampleMean, div_eq_mul_inv, mul_comm] using h q r s hs
  exact bounded_product_profile_limit
    (fun n => sampleProfile (w (φ n)) marked₁ q r) (fun n => sampleProfile (w (φ n)) marked₂ q r)
    (fun n => sampleProfile_measurable _ _ _ _) (fun n => sampleProfile_measurable _ _ _ _)
    (fun n t => sampleProfile_unit _ _ _ _ t) (fun n t => sampleProfile_unit _ _ _ _ t)
    _ _ (hlim marked₁) (hlim marked₂) E hE

theorem HalfResidueProfileLimits.rounded_sample_product {ratio : ℝ} {w : NearFullWindows ratio}
    {φ : ℕ → ℕ} (h : HalfResidueProfileLimits w φ) (hφ : StrictMono φ)
    (q : ℕ) (r : Fin q) (marked₁ marked₂ : Bool) (E : Set (ℝ × ℝ)) (hE : MeasurableSet E)
    (hboundary : ((volume.restrict (Set.Icc 1 ratio)).prod (volume.restrict (Set.Icc 1 ratio)))
      (frontier E) = 0) :
    Tendsto (fun n => ∫ z in
      (Prod.map (roundedPoint (w (φ n)).scale q r) (roundedPoint (w (φ n)).scale q r)) ⁻¹' E,
      sampleProfile (w (φ n)) marked₁ q r z.1 * sampleProfile (w (φ n)) marked₂ q r z.2
      ∂(volume.restrict (Set.Icc 1 ratio)).prod (volume.restrict (Set.Icc 1 ratio))) atTop
      (nhds (sampleMean marked₁ * sampleMean marked₂ *
        ((volume.restrict (Set.Icc 1 ratio)).prod (volume.restrict (Set.Icc 1 ratio))).real E)) := by
  let f : ℕ → (ℝ × ℝ) → ℝ := fun n z =>
    sampleProfile (w (φ n)) marked₁ q r z.1 * sampleProfile (w (φ n)) marked₂ q r z.2
  let R : ℕ → (ℝ × ℝ) → (ℝ × ℝ) := fun n =>
    Prod.map (roundedPoint (w (φ n)).scale q r) (roundedPoint (w (φ n)).scale q r)
  have hf : ∀ n, Measurable (f n) := fun n =>
    ((sampleProfile_measurable _ _ _ _).comp measurable_fst).mul
      ((sampleProfile_measurable _ _ _ _).comp measurable_snd)
  have hunit : ∀ n z, 0 ≤ f n z ∧ f n z ≤ 1 := by
    intro n z
    have hx := sampleProfile_unit (w (φ n)) marked₁ q r z.1
    have hy := sampleProfile_unit (w (φ n)) marked₂ q r z.2
    exact ⟨mul_nonneg hx.1 hy.1,
      (mul_le_mul_of_nonneg_right hx.2 hy.1).trans (by simpa only [one_mul] using hy.2)⟩
  have hR : ∀ n, Measurable (R n) := fun n =>
    (measurable_roundedPoint _ _ _).prodMap (measurable_roundedPoint _ _ _)
  exact bounded_profile_moving_set_limit f hf hunit R hR
    (w.rounded_pair_tendsto_ae hφ r.pos r) E hE hboundary _ (h.sample_product q r marked₁ marked₂ E hE)

theorem HalfResidueProfileLimits.discrete_pair_limit {ratio : ℝ} {w : NearFullWindows ratio}
    {φ : ℕ → ℕ} (h : HalfResidueProfileLimits w φ) (hφ : StrictMono φ)
    (q : ℕ) (r : Fin q) (marked₁ marked₂ : Bool) (E : Set (ℝ × ℝ)) (hE : MeasurableSet E)
    (hboundary : volume (frontier E) = 0) {ε : ℝ} (hε : 0 < ε)
    (hsafe : E ⊆ Set.Icc (1 + ε) (ratio - ε) ×ˢ Set.Icc (1 + ε) (ratio - ε)) :
    Tendsto (fun n => ((q : ℝ) / (w (φ n)).scale) ^ 2 *
      ∑ p ∈ residueGridPairs (w (φ n)).scale q r ratio E,
        sampleMark (w (φ n)) marked₁ (q * p.1 + r) * sampleMark (w (φ n)) marked₂ (q * p.2 + r))
      atTop (nhds (sampleMean marked₁ * sampleMean marked₂ * volume.real E)) := by
  let μ := (volume.restrict (Set.Icc 1 ratio)).prod (volume.restrict (Set.Icc 1 ratio))
  have hμ : μ = volume.restrict (Set.Icc 1 ratio ×ˢ Set.Icc (1 : ℝ) ratio) := by
    dsimp [μ]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hsub : E ⊆ Set.Icc 1 ratio ×ˢ Set.Icc (1 : ℝ) ratio := by
    intro z hz
    have hh := hsafe hz
    exact ⟨⟨by linarith [hh.1.1], by linarith [hh.1.2]⟩,
      ⟨by linarith [hh.2.1], by linarith [hh.2.2]⟩⟩
  have hμboundary : μ (frontier E) = 0 := by
    rw [hμ, Measure.restrict_apply measurableSet_frontier]
    exact measure_mono_null Set.inter_subset_left hboundary
  have hmass : μ.real E = volume.real E := by
    rw [hμ, measureReal_restrict_apply hE, Set.inter_eq_left.mpr hsub]
  have hlim := h.rounded_sample_product hφ q r marked₁ marked₂ E hE hμboundary
  have hscale : Tendsto (fun n => ((w (φ n)).scale : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (w.scale_tendsto.comp hφ.tendsto_atTop)
  have hmesh : ∀ᶠ n in atTop, (q : ℝ) / (w (φ n)).scale ≤ ε :=
    ((tendsto_order.mp (hscale.const_div_atTop (q : ℝ))).2 ε hε).mono (fun _ hn => hn.le)
  have heq : ∀ᶠ n in atTop, (∫ z in
      (Prod.map (roundedPoint (w (φ n)).scale q r) (roundedPoint (w (φ n)).scale q r)) ⁻¹' E,
        sampleProfile (w (φ n)) marked₁ q r z.1 * sampleProfile (w (φ n)) marked₂ q r z.2 ∂μ) =
      ((q : ℝ) / (w (φ n)).scale) ^ 2 *
        ∑ p ∈ residueGridPairs (w (φ n)).scale q r ratio E,
          sampleMark (w (φ n)) marked₁ (q * p.1 + r) * sampleMark (w (φ n)) marked₂ (q * p.2 + r) := by
    filter_upwards [hmesh] with n hn
    let F := fun p : ℕ × ℕ => sampleMark (w (φ n)) marked₁ (q * p.1 + r) *
      sampleMark (w (φ n)) marked₂ (q * p.2 + r)
    have hF : ∀ p, 0 ≤ F p ∧ F p ≤ 1 := by
      intro p
      have hx := sampleMark_unit (w (φ n)) marked₁ (q * p.1 + r)
      have hy := sampleMark_unit (w (φ n)) marked₂ (q * p.2 + r)
      exact ⟨mul_nonneg hx.1 hy.1,
        (mul_le_mul_of_nonneg_right hx.2 hy.1).trans (by simpa only [one_mul] using hy.2)⟩
    have hN : 0 < (w (φ n)).scale := by have := (w (φ n)).scale_lower; omega
    have hh := rounded_grid_integral_eq hN r.pos r ratio E hE F hF hn hsafe
    simpa only [sampleProfile_grid, F, Prod.map_fst, Prod.map_snd] using hh
  have hlim' := hlim.congr' heq
  change Tendsto _ atTop (nhds (sampleMean marked₁ * sampleMean marked₂ * μ.real E)) at hlim'
  rwa [hmass] at hlim'

end
end Erdos197Density

import Erdos197Density.WindowHalfProfiles
import Erdos197Density.WindowQuantization
import Erdos197Density.WindowMovingSets

/-! Rounded two-coordinate samples of the half-density profiles. -/

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

noncomputable def roundedPoint (N q r : ℕ) (t : ℝ) : ℝ :=
  ((q * gridIndex N q t + r : ℕ) : ℝ) / N

theorem measurable_roundedPoint (N q r : ℕ) : Measurable (roundedPoint N q r) :=
  (measurable_of_countable (fun k : ℕ => ((q * k + r : ℕ) : ℝ) / N)).comp (measurable_gridIndex N q)

theorem NearFullWindows.roundedPoint_tendsto {ratio : ℝ} (w : NearFullWindows ratio)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {q : ℕ} (hq : 0 < q) (r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => roundedPoint (w (φ n)).scale q r t) atTop (nhds t) := by
  have hscale : Tendsto (fun n => ((w (φ n)).scale : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (w.scale_tendsto.comp hφ.tendsto_atTop)
  have hfloor := w.scaled_floor_tendsto hφ hq ht
  have heq : (fun n => roundedPoint (w (φ n)).scale q r t) =
      (fun n => (q : ℝ) * ⌊((w (φ n)).scale : ℝ) * t / q⌋₊ / (w (φ n)).scale +
        (r : ℝ) / (w (φ n)).scale) := by
    funext n
    dsimp [roundedPoint, gridIndex]
    push_cast
    ring
  rw [heq]
  simpa only [add_zero] using hfloor.add (hscale.const_div_atTop (r : ℝ))

theorem NearFullWindows.rounded_pair_tendsto_ae {ratio : ℝ} (w : NearFullWindows ratio)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {q : ℕ} (hq : 0 < q) (r : ℕ) :
    ∀ᵐ z ∂(volume.restrict (Set.Icc 1 ratio)).prod (volume.restrict (Set.Icc 1 ratio)),
      Tendsto (fun n => Prod.map (roundedPoint (w (φ n)).scale q r)
        (roundedPoint (w (φ n)).scale q r) z) atTop (nhds z) := by
  have hsupport : ∀ᵐ z ∂(volume.restrict (Set.Icc 1 ratio)).prod (volume.restrict (Set.Icc 1 ratio)),
      z ∈ (Set.Icc (1 : ℝ) ratio) ×ˢ Set.Icc 1 ratio := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  filter_upwards [hsupport] with z hz
  exact (w.roundedPoint_tendsto hφ hq r (by have := hz.1.1; linarith)).prodMk_nhds
    (w.roundedPoint_tendsto hφ hq r (by have := hz.2.1; linarith))

theorem HalfResidueProfileLimits.rounded_product {ratio : ℝ} {w : NearFullWindows ratio}
    {φ : ℕ → ℕ} (h : HalfResidueProfileLimits w φ) (hφ : StrictMono φ)
    (q : ℕ) (r : Fin q) (E : Set (ℝ × ℝ)) (hE : MeasurableSet E)
    (hboundary : ((volume.restrict (Set.Icc 1 ratio)).prod (volume.restrict (Set.Icc 1 ratio)))
      (frontier E) = 0) :
    Tendsto (fun n => ∫ z in
      (Prod.map (roundedPoint (w (φ n)).scale q r) (roundedPoint (w (φ n)).scale q r)) ⁻¹' E,
      (w (φ n)).residueProfile q r z.1 * (w (φ n)).residueProfile q r z.2
      ∂(volume.restrict (Set.Icc 1 ratio)).prod (volume.restrict (Set.Icc 1 ratio))) atTop
      (nhds (((volume.restrict (Set.Icc 1 ratio)).prod (volume.restrict (Set.Icc 1 ratio))).real E / 4)) := by
  let f : ℕ → (ℝ × ℝ) → ℝ := fun n z =>
    (w (φ n)).residueProfile q r z.1 * (w (φ n)).residueProfile q r z.2
  let R : ℕ → (ℝ × ℝ) → (ℝ × ℝ) := fun n =>
    Prod.map (roundedPoint (w (φ n)).scale q r) (roundedPoint (w (φ n)).scale q r)
  have hf : ∀ n, Measurable (f n) := by
    intro n
    exact (((w (φ n)).residueProfile_measurable q r).comp measurable_fst).mul
      (((w (φ n)).residueProfile_measurable q r).comp measurable_snd)
  have hunit : ∀ n z, 0 ≤ f n z ∧ f n z ≤ 1 := by
    intro n z
    have hx := (w (φ n)).residueProfile_unit q r z.1
    have hy := (w (φ n)).residueProfile_unit q r z.2
    exact ⟨mul_nonneg hx.1 hy.1,
      (mul_le_mul_of_nonneg_right hx.2 hy.1).trans (by simpa only [one_mul] using hy.2)⟩
  have hR : ∀ n, Measurable (R n) := fun n =>
    (measurable_roundedPoint _ _ _).prodMap (measurable_roundedPoint _ _ _)
  exact bounded_profile_moving_set_limit f hf hunit R hR
    (w.rounded_pair_tendsto_ae hφ r.pos r) E hE hboundary _ (h.product q r E hE)

end Erdos197Density

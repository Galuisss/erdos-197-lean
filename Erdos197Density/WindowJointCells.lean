import Erdos197Density.WindowJointLimits

/-! Finite sums represented by rounded two-coordinate profile integrals. -/

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

noncomputable section
open Classical

def residueGridPoint (N q r : ℕ) (p : ℕ × ℕ) : ℝ × ℝ :=
  (((q * p.1 + r : ℕ) : ℝ) / N, ((q * p.2 + r : ℕ) : ℝ) / N)

def residueGridPairs (N q r : ℕ) (ratio : ℝ) (E : Set (ℝ × ℝ)) : Finset (ℕ × ℕ) :=
  let K := ⌊(N : ℝ) * ratio / q⌋₊ + 1
  ((Finset.range K).product (Finset.range K)).filter (fun p => residueGridPoint N q r p ∈ E)

theorem gridCell_inside_window {N q r k : ℕ} (hN : 0 < N) (hr : r < q)
    {ratio ε : ℝ} (hmesh : (q : ℝ) / N ≤ ε)
    (hpoint : ((q * k + r : ℕ) : ℝ) / N ∈ Set.Icc (1 + ε) (ratio - ε)) :
    gridCell N q k ⊆ Set.Icc 1 ratio := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hrq : (r : ℝ) / N ≤ (q : ℝ) / N := by
    apply div_le_div_of_nonneg_right _ hNR.le
    exact_mod_cast hr.le
  have hrpos : (0 : ℝ) ≤ (r : ℝ) / N := by positivity
  have heq : ((q * k + r : ℕ) : ℝ) / N = (q : ℝ) * k / N + (r : ℝ) / N := by
    push_cast
    ring
  have hend : (q : ℝ) * ((k : ℝ) + 1) / N = (q : ℝ) * k / N + (q : ℝ) / N := by ring
  intro t ht
  obtain ⟨ht₁, ht₂⟩ := ht
  obtain ⟨hp₁, hp₂⟩ := hpoint
  rw [hend] at ht₂
  exact ⟨by linarith, by linarith⟩

theorem gridIndex_lt_bound {N q : ℕ} (hq : 0 < q) {t ratio : ℝ} (ht : t ≤ ratio) :
    gridIndex N q t < ⌊(N : ℝ) * ratio / q⌋₊ + 1 := by
  have hh : gridIndex N q t ≤ ⌊(N : ℝ) * ratio / q⌋₊ := Nat.floor_mono (by gcongr)
  omega

theorem rounded_grid_integral_eq {N q : ℕ} (hN : 0 < N) (hq : 0 < q) (r : Fin q)
    (ratio : ℝ) (E : Set (ℝ × ℝ)) (hE : MeasurableSet E)
    (F : ℕ × ℕ → ℝ) (hF : ∀ p, 0 ≤ F p ∧ F p ≤ 1) {ε : ℝ}
    (hmesh : (q : ℝ) / N ≤ ε)
    (hsafe : E ⊆ Set.Icc (1 + ε) (ratio - ε) ×ˢ Set.Icc (1 + ε) (ratio - ε)) :
    (∫ z in (Prod.map (roundedPoint N q r) (roundedPoint N q r)) ⁻¹' E,
      F (Prod.map (gridIndex N q) (gridIndex N q) z)
      ∂(volume.restrict (Set.Icc 1 ratio)).prod (volume.restrict (Set.Icc 1 ratio))) =
      ((q : ℝ) / N) ^ 2 * ∑ p ∈ residueGridPairs N q r ratio E, F p := by
  let P := residueGridPairs N q r ratio E
  let Q := Prod.map (gridIndex N q) (gridIndex N q)
  let μ := (volume.restrict (Set.Icc 1 ratio)).prod (volume.restrict (Set.Icc 1 ratio))
  have hcells : ∀ p ∈ P, gridCell N q p.1 ⊆ Set.Icc 1 ratio ∧
      gridCell N q p.2 ⊆ Set.Icc 1 ratio := by
    intro p hp
    have hpE := (Finset.mem_filter.mp hp).2
    have hpSafe := hsafe hpE
    exact ⟨gridCell_inside_window hN r.isLt hmesh hpSafe.1,
      gridCell_inside_window hN r.isLt hmesh hpSafe.2⟩
  have hsupport : ∀ᵐ z ∂μ, z ∈ Set.Icc (1 : ℝ) ratio ×ˢ Set.Icc 1 ratio := by
    dsimp [μ]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hintegral : (∫ z in (Prod.map (roundedPoint N q r) (roundedPoint N q r)) ⁻¹' E,
      F (Q z) ∂μ) =
      ∫ z, if Q z ∈ P then F (Q z) else 0 ∂μ := by
    rw [← integral_indicator (hE.preimage ((measurable_roundedPoint _ _ _).prodMap
      (measurable_roundedPoint _ _ _)))]
    apply integral_congr_ae
    filter_upwards [hsupport] with z hz
    have h₁ := gridIndex_lt_bound (N := N) hq hz.1.2
    have h₂ := gridIndex_lt_bound (N := N) hq hz.2.2
    have hmem : Q z ∈ P ↔ Prod.map (roundedPoint N q r) (roundedPoint N q r) z ∈ E := by
      have hbound : Q z ∈ (Finset.range (⌊(N : ℝ) * ratio / q⌋₊ + 1)).product
          (Finset.range (⌊(N : ℝ) * ratio / q⌋₊ + 1)) :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr h₁, Finset.mem_range.mpr h₂⟩
      constructor
      · intro hp
        exact (Finset.mem_filter.mp hp).2
      · intro he
        exact Finset.mem_filter.mpr ⟨hbound, he⟩
    by_cases he : Prod.map (roundedPoint N q r) (roundedPoint N q r) z ∈ E
    · have hp := hmem.mpr he
      simp [Set.indicator, he, hp]
    · have hp := mt hmem.mp he
      simp [Set.indicator, he, hp]
  rw [hintegral]
  exact quantized_integral_finset hN hq (by norm_num : (0 : ℝ) ≤ 1) P F hF hcells

theorem AnchoredWindow.rounded_product_integral_eq {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) {q : ℕ} (hq : 0 < q) (r : Fin q)
    (E : Set (ℝ × ℝ)) (hE : MeasurableSet E) {ε : ℝ}
    (hmesh : (q : ℝ) / w.scale ≤ ε)
    (hsafe : E ⊆ Set.Icc (1 + ε) (ratio - ε) ×ˢ Set.Icc (1 + ε) (ratio - ε)) :
    (∫ z in (Prod.map (roundedPoint w.scale q r) (roundedPoint w.scale q r)) ⁻¹' E,
      w.residueProfile q r z.1 * w.residueProfile q r z.2
      ∂(volume.restrict (Set.Icc 1 ratio)).prod (volume.restrict (Set.Icc 1 ratio))) =
      ((q : ℝ) / w.scale) ^ 2 *
        ∑ p ∈ residueGridPairs w.scale q r ratio E,
          w.mark (q * p.1 + r) * w.mark (q * p.2 + r) := by
  have hN : 0 < w.scale := by have := w.scale_lower; omega
  let F := fun p : ℕ × ℕ => w.mark (q * p.1 + r) * w.mark (q * p.2 + r)
  have hF : ∀ p, 0 ≤ F p ∧ F p ≤ 1 := by
    intro p
    have hx := w.mark_unit (q * p.1 + r)
    have hy := w.mark_unit (q * p.2 + r)
    exact ⟨mul_nonneg hx.1 hy.1,
      (mul_le_mul_of_nonneg_right hx.2 hy.1).trans (by simpa only [one_mul] using hy.2)⟩
  exact rounded_grid_integral_eq hN hq r ratio E hE F hF hmesh hsafe

end
end Erdos197Density

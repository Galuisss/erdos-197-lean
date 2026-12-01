import Erdos197Density.WindowCells

/-! Uniform cell weights for the discretized residue coordinates. -/

namespace Erdos197Density

open MeasureTheory

noncomputable def gridIndex (N q : ℕ) (t : ℝ) : ℕ := ⌊(N : ℝ) * t / q⌋₊

def gridCell (N q k : ℕ) : Set ℝ :=
  Set.Ico ((q : ℝ) * k / N) ((q : ℝ) * ((k : ℝ) + 1) / N)

theorem measurable_gridIndex (N q : ℕ) : Measurable (gridIndex N q) :=
  ((measurable_id.const_mul (N : ℝ)).div_const q).nat_floor

theorem gridIndex_cell {N q k : ℕ} (hN : 0 < N) (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) :
    gridIndex N q t = k ↔ t ∈ gridCell N q k := floor_scaled_eq_iff hN hq ht

theorem gridIndex_map_singleton {N q k : ℕ} (hN : 0 < N) (hq : 0 < q)
    {left right : ℝ} (hleft : 0 ≤ left) (hcell : gridCell N q k ⊆ Set.Icc left right) :
    (Measure.map (gridIndex N q) (volume.restrict (Set.Icc left right))).real {k} = (q : ℝ) / N := by
  have hset : (gridIndex N q) ⁻¹' {k} ∩ Set.Icc left right = gridCell N q k := by
    ext t
    change (gridIndex N q t = k ∧ t ∈ Set.Icc left right) ↔ t ∈ gridCell N q k
    constructor
    · intro ⟨hk, ht⟩
      exact (gridIndex_cell hN hq (hleft.trans ht.1)).mp hk
    · intro ht
      have hw := hcell ht
      exact ⟨(gridIndex_cell hN hq (hleft.trans hw.1)).mpr ht, hw⟩
  rw [map_measureReal_apply (measurable_gridIndex N q) (measurableSet_singleton k),
    measureReal_restrict_apply ((measurable_gridIndex N q) (measurableSet_singleton k)), hset]
  have hab : (q : ℝ) * k / N ≤ (q : ℝ) * ((k : ℝ) + 1) / N := by
    gcongr
    linarith
  rw [gridCell, Real.volume_real_Ico_of_le hab]
  ring

theorem quantized_integral_finset {N q : ℕ} (hN : 0 < N) (hq : 0 < q)
    {left right : ℝ} (hleft : 0 ≤ left)
    (P : Finset (ℕ × ℕ)) (F : ℕ × ℕ → ℝ) (hF : ∀ p, 0 ≤ F p ∧ F p ≤ 1)
    (hcells : ∀ p ∈ P, gridCell N q p.1 ⊆ Set.Icc left right ∧
      gridCell N q p.2 ⊆ Set.Icc left right) :
    (∫ z, if Prod.map (gridIndex N q) (gridIndex N q) z ∈ P then
      F (Prod.map (gridIndex N q) (gridIndex N q) z) else 0
      ∂(volume.restrict (Set.Icc left right)).prod (volume.restrict (Set.Icc left right))) =
        ((q : ℝ) / N) ^ 2 * ∑ p ∈ P, F p := by
  classical
  let μ := volume.restrict (Set.Icc left right)
  let Q := Prod.map (gridIndex N q) (gridIndex N q)
  let H := fun p : ℕ × ℕ => if p ∈ P then F p else 0
  have hQ : Measurable Q := (measurable_gridIndex N q).prodMap (measurable_gridIndex N q)
  have hH : Measurable H := measurable_of_countable H
  have hint : Integrable H (Measure.map Q (μ.prod μ)) := by
    apply Integrable.of_bound hH.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall (fun p => by
      by_cases hp : p ∈ P
      · simpa only [H, hp, ite_true, Real.norm_eq_abs, abs_of_nonneg (hF p).1] using (hF p).2
      · simp only [H, hp, ite_false, norm_zero, zero_le_one])
  have hweight : ∀ p ∈ P, (Measure.map Q (μ.prod μ)).real {p} = ((q : ℝ) / N) ^ 2 := by
    intro p hp
    rw [← Measure.map_prod_map μ μ (measurable_gridIndex N q) (measurable_gridIndex N q)]
    have he : ({p} : Set (ℕ × ℕ)) = {p.1} ×ˢ {p.2} := by ext z; simp [Prod.ext_iff]
    rw [he, measureReal_prod_prod,
      gridIndex_map_singleton hN hq hleft (hcells p hp).1,
      gridIndex_map_singleton hN hq hleft (hcells p hp).2]
    ring
  calc
    _ = ∫ p, H p ∂Measure.map Q (μ.prod μ) :=
      (integral_map_of_stronglyMeasurable hQ hH.stronglyMeasurable).symm
    _ = ∑' p, (Measure.map Q (μ.prod μ)).real {p} * H p := by
      simpa only [smul_eq_mul] using integral_countable hint
    _ = ∑ p ∈ P, (Measure.map Q (μ.prod μ)).real {p} * F p := by
      rw [tsum_eq_sum (s := P) (fun p hp => by simp only [H, hp, ite_false, mul_zero])]
      apply Finset.sum_congr rfl
      intro p hp
      simp only [H, hp, ite_true]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [hweight p hp]

end Erdos197Density

import Erdos197Density.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace Erdos197Density.WindowAffineGeometry

open MeasureTheory Set
noncomputable section

/-- The coordinates of the two selected entries in an arithmetic progression. -/
def pairMap (j k : ℕ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![1, (j : ℝ); 1, (k : ℝ)]

@[simp] theorem pairMap_apply (j k : ℕ) (z : ℝ × ℝ) :
    pairMap j k z = (z.1 + j * z.2, z.1 + k * z.2) := by
  simp only [pairMap, Matrix.toLin_finTwoProd_apply, one_mul]

@[simp] theorem pairMap_det (j k : ℕ) :
    LinearMap.det (pairMap j k) = (k : ℝ) - j := by
  simp [pairMap, LinearMap.det_toLin, Matrix.det_fin_two_of]

def pairEquiv (j k : ℕ) (hjk : j < k) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ((pairMap j k).equivOfDetNeZero (by
    rw [pairMap_det]
    exact sub_ne_zero.mpr (by exact_mod_cast hjk.ne'))).toContinuousLinearEquiv

@[simp] theorem pairEquiv_apply (j k : ℕ) (hjk : j < k) (z : ℝ × ℝ) :
    pairEquiv j k hjk z = (z.1 + j * z.2, z.1 + k * z.2) := by
  change pairMap j k z = _
  exact pairMap_apply j k z

@[simp] theorem pairEquiv_det (j k : ℕ) (hjk : j < k) :
    LinearMap.det (pairEquiv j k hjk : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = (k : ℝ) - j :=
  pairMap_det j k

theorem pairEquiv_symm_apply (j k : ℕ) (hjk : j < k) (z : ℝ × ℝ) :
    (pairEquiv j k hjk).symm z =
      (((k : ℝ) * z.1 - j * z.2) / ((k : ℝ) - j), (z.2 - z.1) / ((k : ℝ) - j)) := by
  have hne : (k : ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk.ne')
  apply (pairEquiv j k hjk).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, pairEquiv_apply]
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

@[simp] theorem pairEquiv_symm_fst (j k : ℕ) (hjk : j < k) (z : ℝ × ℝ) :
    ((pairEquiv j k hjk).symm z).1 =
      ((k : ℝ) * z.1 - j * z.2) / ((k : ℝ) - j) := by
  rw [pairEquiv_symm_apply]

@[simp] theorem pairEquiv_symm_snd (j k : ℕ) (hjk : j < k) (z : ℝ × ℝ) :
    ((pairEquiv j k hjk).symm z).2 = (z.2 - z.1) / ((k : ℝ) - j) := by
  rw [pairEquiv_symm_apply]

def region (j k : ℕ) (hjk : j < k) (A B C D : ℝ) : Set (ℝ × ℝ) :=
  pairEquiv j k hjk '' (Ico A B ×ˢ Ico C D)

theorem mem_region_iff (j k : ℕ) (hjk : j < k) (A B C D : ℝ) (z : ℝ × ℝ) :
    z ∈ region j k hjk A B C D ↔
      ((pairEquiv j k hjk).symm z).1 ∈ Ico A B ∧
      ((pairEquiv j k hjk).symm z).2 ∈ Ico C D := by
  change z ∈ pairEquiv j k hjk '' _ ↔ _
  rw [ContinuousLinearEquiv.image_eq_preimage_symm]
  rfl

theorem measurableSet_region (j k : ℕ) (hjk : j < k) (A B C D : ℝ) :
    MeasurableSet (region j k hjk A B C D) := by
  rw [region, ContinuousLinearEquiv.image_eq_preimage_symm]
  exact (measurableSet_Ico.prod measurableSet_Ico).preimage
    (pairEquiv j k hjk).symm.continuous.measurable

theorem volume_image_pairEquiv (j k : ℕ) (hjk : j < k) (s : Set (ℝ × ℝ)) :
    volume (pairEquiv j k hjk '' s) = ENNReal.ofReal ((k : ℝ) - j) * volume s := by
  rw [Measure.addHaar_image_continuousLinearEquiv volume, pairEquiv_det,
    abs_of_pos (show (0 : ℝ) < k - j by exact_mod_cast (sub_pos.mpr (show (j : ℤ) < k by exact_mod_cast hjk)))]

private theorem volume_frontier_Ico (a b : ℝ) : volume (frontier (Ico a b)) = 0 := by
  by_cases hab : a < b
  · rw [frontier_Ico hab]
    exact Set.Finite.measure_zero (by simp : ({a, b} : Set ℝ).Finite) volume
  · rw [Ico_eq_empty_of_le (le_of_not_gt hab), frontier_empty, measure_empty]

theorem volume_frontier_rectangle (A B C D : ℝ) :
    volume (frontier (Ico A B ×ˢ Ico C D)) = 0 := by
  rw [frontier_prod_eq]
  apply measure_union_null
  · rw [Measure.volume_eq_prod, Measure.prod_prod, volume_frontier_Ico, mul_zero]
  · rw [Measure.volume_eq_prod, Measure.prod_prod, volume_frontier_Ico, zero_mul]

theorem volume_frontier_region (j k : ℕ) (hjk : j < k) (A B C D : ℝ) :
    volume (frontier (region j k hjk A B C D)) = 0 := by
  change volume (frontier ((pairEquiv j k hjk).toHomeomorph '' _)) = 0
  rw [← Homeomorph.image_frontier]
  change volume (pairEquiv j k hjk '' frontier (Ico A B ×ˢ Ico C D)) = 0
  rw [volume_image_pairEquiv, volume_frontier_rectangle, mul_zero]

theorem volume_region (j k : ℕ) (hjk : j < k) (A B C D : ℝ) :
    volume (region j k hjk A B C D) =
      ENNReal.ofReal ((k : ℝ) - j) * ENNReal.ofReal (B - A) * ENNReal.ofReal (D - C) := by
  rw [region, volume_image_pairEquiv, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ico, Real.volume_Ico, mul_assoc]

theorem volume_real_region (j k : ℕ) (hjk : j < k) {A B C D : ℝ}
    (hAB : A ≤ B) (hCD : C ≤ D) :
    volume.real (region j k hjk A B C D) = ((k - j : ℕ) : ℝ) * (B - A) * (D - C) := by
  rw [measureReal_def, volume_region, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (show (j : ℝ) ≤ k by exact_mod_cast hjk.le)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hAB), ENNReal.toReal_ofReal (sub_nonneg.mpr hCD),
    Nat.cast_sub hjk.le]

/-- The rectangle used for sampling remains strictly inside the window. -/
theorem region_subset_inner {ratio : ℝ} (hratio : 1 < ratio) {j k : ℕ}
    (hjk : j < k) (hk : k ≤ 300) :
    let ε := (ratio - 1) / 4
    region j k hjk (1 + ε) (1 + 2 * ε) (ε / 1000) (2 * ε / 1000) ⊆
      Icc (1 + ε) (ratio - ε) ×ˢ Icc (1 + ε) (ratio - ε) := by
  dsimp only
  rintro z ⟨⟨x, d⟩, ⟨hx, hd⟩, rfl⟩
  rw [pairEquiv_apply]
  have he : 0 < (ratio - 1) / 4 := by linarith
  have hjR : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hj300 : (j : ℝ) ≤ 300 := by exact_mod_cast (hjk.le.trans hk)
  have hk300 : (k : ℝ) ≤ 300 := by exact_mod_cast hk
  have hd0 : 0 ≤ d := by linarith [hd.1]
  have hjd := mul_nonneg hjR hd0
  have hkd := mul_nonneg hkR hd0
  have hjd' := mul_le_mul_of_nonneg_right hj300 hd0
  have hkd' := mul_le_mul_of_nonneg_right hk300 hd0
  change (1 + (ratio - 1) / 4 ≤ x + j * d ∧ x + j * d ≤ ratio - (ratio - 1) / 4) ∧
    (1 + (ratio - 1) / 4 ≤ x + k * d ∧ x + k * d ≤ ratio - (ratio - 1) / 4)
  constructor <;> constructor <;> linarith [hx.1, hx.2, hd.2]

/-- A same-residue pair has a particularly simple inverse coordinate. -/
theorem pairEquiv_symm_residue (j k : ℕ) (hjk : j < k) {N : ℕ} (hN : 0 < N)
    (a b r : ℕ) :
    (pairEquiv j k hjk).symm
      (((((k - j) * a + r : ℕ) : ℝ) / N), ((((k - j) * b + r : ℕ) : ℝ) / N)) =
    ((((((k - j) * a + r : ℕ) : ℝ) - (j : ℝ) * ((b : ℝ) - a)) / N),
      (((b : ℝ) - a) / N)) := by
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hgap : (k : ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk.ne')
  rw [pairEquiv_symm_apply]
  apply Prod.ext <;> dsimp <;> push_cast <;> rw [Nat.cast_sub hjk.le] <;> field_simp <;> ring

/-- Recover an integer progression from its two entries in one residue class. -/
theorem recover_nat_of_mem_region {j k N a b r : ℕ} (hjk : j < k) (hN : 0 < N)
    {A B C D : ℝ} (hA : 0 ≤ A) (hC : 0 < C)
    (hmem : (((((k - j) * a + r : ℕ) : ℝ) / N),
      ((((k - j) * b + r : ℕ) : ℝ) / N)) ∈ region j k hjk A B C D) :
    a < b ∧ j * (b - a) ≤ (k - j) * a + r ∧
      ((k - j) * a + r - j * (b - a)) + j * (b - a) = (k - j) * a + r ∧
      ((k - j) * a + r - j * (b - a)) + k * (b - a) = (k - j) * b + r ∧
      (((((k - j) * a + r - j * (b - a) : ℕ) : ℝ) / N),
        (((b - a : ℕ) : ℝ) / N)) ∈ Ico A B ×ˢ Ico C D := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hinv := (mem_region_iff j k hjk A B C D _).mp hmem
  rw [pairEquiv_symm_residue j k hjk hN] at hinv
  have habR : (a : ℝ) < b := by
    have hd : 0 < ((b : ℝ) - a) / N := hC.trans_le hinv.2.1
    have hh : 0 < (b : ℝ) - a := (div_pos_iff_of_pos_right hNR).mp hd
    linarith
  have hab : a < b := by exact_mod_cast habR
  have hxR : (j : ℝ) * ((b : ℝ) - a) ≤ (((k - j) * a + r : ℕ) : ℝ) := by
    have hx : 0 ≤ (((((k - j) * a + r : ℕ) : ℝ) - (j : ℝ) * ((b : ℝ) - a)) / N) :=
      hA.trans hinv.1.1
    have hh := (le_div_iff₀ hNR).mp hx
    linarith
  have hxNat : j * (b - a) ≤ (k - j) * a + r := by
    have hxCast : ((j * (b - a) : ℕ) : ℝ) ≤ (((k - j) * a + r : ℕ) : ℝ) := by
      simpa only [Nat.cast_sub hab.le, Nat.cast_mul] using hxR
    exact_mod_cast hxCast
  have hxEq := Nat.sub_add_cancel hxNat
  have hyEq : ((k - j) * a + r - j * (b - a)) + k * (b - a) = (k - j) * b + r := by
    have hd := Nat.sub_add_cancel hab.le
    have hk := Nat.sub_add_cancel hjk.le
    nlinarith
  refine ⟨hab, hxNat, hxEq, hyEq, ?_⟩
  change _ ∈ Ico A B ∧ _ ∈ Ico C D
  simpa only [Nat.cast_sub hxNat, Nat.cast_mul, Nat.cast_sub hab.le] using hinv

/-- Integer progression coordinates parametrize exactly the congruent pairs. -/
def intPairEquiv (j k : ℕ) (hjk : j < k) : (ℤ × ℤ) ≃
    {z : ℤ × ℤ // z.1 ≡ z.2 [ZMOD ((k - j : ℕ) : ℤ)]} where
  toFun z := ⟨(z.1 + (j : ℤ) * z.2, z.1 + (k : ℤ) * z.2), by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨z.2, ?_⟩
    rw [Nat.cast_sub hjk.le]
    ring⟩
  invFun z :=
    let d := (z.val.2 - z.val.1) / ((k - j : ℕ) : ℤ)
    (z.val.1 - (j : ℤ) * d, d)
  left_inv z := by
    have hq : ((k - j : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hjk).ne'
    have hdiff : z.1 + (k : ℤ) * z.2 - (z.1 + (j : ℤ) * z.2) =
        ((k - j : ℕ) : ℤ) * z.2 := by
      rw [Nat.cast_sub hjk.le]
      ring
    change (z.1 + (j : ℤ) * z.2 - (j : ℤ) *
      ((z.1 + (k : ℤ) * z.2 - (z.1 + (j : ℤ) * z.2)) / ((k - j : ℕ) : ℤ)),
      (z.1 + (k : ℤ) * z.2 - (z.1 + (j : ℤ) * z.2)) / ((k - j : ℕ) : ℤ)) = z
    rw [hdiff, Int.mul_ediv_cancel_left _ hq]
    ext <;> dsimp <;> ring
  right_inv z := by
    let d := (z.val.2 - z.val.1) / ((k - j : ℕ) : ℤ)
    have hd : d * ((k - j : ℕ) : ℤ) = z.val.2 - z.val.1 :=
      Int.ediv_mul_cancel (Int.modEq_iff_dvd.mp z.property)
    apply Subtype.ext
    change (z.val.1 - (j : ℤ) * d + (j : ℤ) * d,
      z.val.1 - (j : ℤ) * d + (k : ℤ) * d) = z.val
    simp only [Nat.cast_sub hjk.le] at hd
    apply Prod.ext <;> dsimp
    · ring
    · nlinarith

@[simp] theorem intPairEquiv_apply (j k : ℕ) (hjk : j < k) (z : ℤ × ℤ) :
    (intPairEquiv j k hjk z).val = (z.1 + j * z.2, z.1 + k * z.2) := rfl

@[simp] theorem intPairEquiv_symm_apply (j k : ℕ) (hjk : j < k)
    (z : {z : ℤ × ℤ // z.1 ≡ z.2 [ZMOD ((k - j : ℕ) : ℤ)]}) :
    (intPairEquiv j k hjk).symm z =
      (z.val.1 - (j : ℤ) * ((z.val.2 - z.val.1) / ((k - j : ℕ) : ℤ)),
        (z.val.2 - z.val.1) / ((k - j : ℕ) : ℤ)) := rfl

end
end Erdos197Density.WindowAffineGeometry

import Erdos197Density.Counting
import Erdos197Density.Translation

namespace Erdos197Density

open Filter Classical
open scoped Topology

private theorem count_succ (S : Set ℕ) (X : ℕ) :
    count S (X + 1) = count S X + if X + 1 ∈ S then 1 else 0 := by
  classical
  unfold count intervalCount
  simp only [max_self, Finset.card_filter]
  exact Finset.sum_Icc_succ_top (a := 1) (b := X) (by omega) _

/-- Translation removes exactly the fixed initial segment from every positive initial count. -/
theorem count_translate_add (S : Set ℕ) (shift X : ℕ) :
    count S (X + shift) = count S shift + count (translateToPositive S shift) X := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [show X + 1 + shift = (X + shift) + 1 by omega, count_succ, ih, count_succ]
    simp [translateToPositive, show 1 ≤ X + 1 by omega, Nat.add_assoc, Nat.add_comm shift 1]

theorem count_translate (S : Set ℕ) (shift X : ℕ) :
    count (translateToPositive S shift) X = count S (X + shift) - count S shift := by
  have := count_translate_add S shift X
  omega

private theorem discrepancy_translate_bound (S : Set ℕ) (shift X : ℕ) :
    |(count S (X + shift) : ℝ) - (X + shift : ℕ) / 2| ≤
      |(count (translateToPositive S shift) X : ℝ) - (X : ℝ) / 2| + (shift : ℝ) / 2 := by
  have hcount : (count S (X + shift) : ℝ) =
      (count S shift : ℝ) + count (translateToPositive S shift) X := by
    exact_mod_cast count_translate_add S shift X
  have hle : (count S shift : ℝ) ≤ shift := by exact_mod_cast count_le S shift
  have hnonneg : (0 : ℝ) ≤ count S shift := Nat.cast_nonneg _
  have hbase : |(count S shift : ℝ) - (shift : ℝ) / 2| ≤ (shift : ℝ) / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ = |((count (translateToPositive S shift) X : ℝ) - (X : ℝ) / 2) +
        ((count S shift : ℝ) - (shift : ℝ) / 2)| := by rw [hcount]; push_cast; ring_nf
    _ ≤ |(count (translateToPositive S shift) X : ℝ) - (X : ℝ) / 2| +
        |(count S shift : ℝ) - (shift : ℝ) / 2| := abs_add_le _ _
    _ ≤ |(count (translateToPositive S shift) X : ℝ) - (X : ℝ) / 2| + (shift : ℝ) / 2 :=
      add_le_add_right hbase _

theorem principalDiscrepancy_translate_bound (R B : Set ℕ) (shift X : ℕ) :
    principalDiscrepancy R B (X + shift) ≤
      principalDiscrepancy (translateToPositive R shift) (translateToPositive B shift) X +
        (shift : ℝ) / 2 := by
  apply max_le
  · exact (discrepancy_translate_bound R shift X).trans
      (add_le_add_left (le_max_left _ _) _)
  · exact (discrepancy_translate_bound B shift X).trans
      (add_le_add_left (le_max_right _ _) _)

end Erdos197Density

namespace Erdos197Density

open Filter
open scoped Topology

private theorem div_log_comparison {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2 * x) :
    x / Real.log x ≤ 2 * (y / Real.log y) := by
  have hxp : 0 < x := by linarith
  have hyp : 0 < y := hxp.trans_le hxy
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog : Real.log y ≤ 2 * Real.log x := by
    calc
      Real.log y ≤ Real.log (2 * x) := Real.log_le_log hyp hy
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hxp.ne'
      _ ≤ 2 * Real.log x := by
        have h₂ := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
        linarith
  calc
    x / Real.log x ≤ y / (Real.log y / 2) :=
      div_le_div₀ hyp.le hxy (by positivity) (by linarith)
    _ = 2 * (y / Real.log y) := by field_simp

/-- A fixed positive tail translation preserves the one-split discrepancy lower bound. -/
theorem OmegaDiscrepancy.translate {R B : Set ℕ} (h : OmegaDiscrepancy R B) (shift : ℕ) :
    OmegaDiscrepancy (translateToPositive R shift) (translateToPositive B shift) := by
  obtain ⟨C, hC, hfreq⟩ := h
  have hc : 0 < C / ((shift : ℝ) + 1) := by positivity
  have hsmallReal := Real.isLittleO_log_id_atTop.bound hc
  have hsmallNat : ∀ᶠ Y : ℕ in atTop,
      |Real.log Y| ≤ C / ((shift : ℝ) + 1) * |(Y : ℝ)| := by
    simpa only [Real.norm_eq_abs, id_eq] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun Y : ℕ => (Y : ℝ)) atTop atTop).eventually hsmallReal
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmallNat
  refine ⟨C / 4, by positivity, frequently_atTop.mpr ?_⟩
  intro M
  obtain ⟨Y, hY, hYtwo, hdisc⟩ := frequently_atTop.mp hfreq (N + M + 2 * shift + 2)
  let X := Y - shift
  have hXeq : X + shift = Y := by dsimp [X]; omega
  have hXM : M ≤ X := by dsimp [X]; omega
  have hXtwo : 2 ≤ X := by dsimp [X]; omega
  have hXshift : shift ≤ X := by dsimp [X]; omega
  have hYlog : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hsmall := hN Y (by omega)
  rw [abs_of_pos hYlog, abs_of_nonneg (Nat.cast_nonneg Y)] at hsmall
  have hsmall' : Real.log Y ≤ (C * Y) / ((shift : ℝ) + 1) := by
    simpa only [div_mul_eq_mul_div] using hsmall
  have hsmallMul := (le_div_iff₀ (by positivity : (0 : ℝ) < (shift : ℝ) + 1)).mp hsmall'
  have hbudget : (shift : ℝ) ≤ C * ((Y : ℝ) / Real.log Y) := by
    have h₁ : (shift : ℝ) + 1 ≤ (C * Y) / Real.log Y :=
      (le_div_iff₀ hYlog).mpr (by nlinarith only [hsmallMul])
    rw [mul_div_assoc] at h₁
    linarith only [h₁]
  have hratio : (X : ℝ) / Real.log X ≤ 2 * ((Y : ℝ) / Real.log Y) := by
    apply div_log_comparison
    · exact_mod_cast hXtwo
    · exact_mod_cast (show X ≤ Y by omega)
    · exact_mod_cast (show Y ≤ 2 * X by omega)
  have hscaled := mul_le_mul_of_nonneg_left hratio (show 0 ≤ C / 4 by positivity)
  have hshift := principalDiscrepancy_translate_bound R B shift X
  rw [hXeq] at hshift
  refine ⟨X, hXM, hXtwo, ?_⟩
  nlinarith only [hdisc, hshift, hbudget, hscaled]

end Erdos197Density

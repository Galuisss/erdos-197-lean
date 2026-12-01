import Erdos197Density.Stationarity

open scoped BigOperators

namespace Erdos197Density

private theorem binaryStationary_difference {q : ℕ} [NeZero q] {anchor : ZMod q}
    {mass : ZMod q → ℝ} (h : BinaryStationary q anchor mass) (t : ZMod q) :
    mass t - mass (t - 1) =
      (∑ r : ZMod q, if 2 * r - anchor - 1 = t then mass r - mass (r - 1) else 0) / 2 := by
  have hpred : ∀ r : ZMod q, 2 * r - anchor - 1 = t - 1 ↔ 2 * r - anchor = t := by
    intro r
    constructor <;> intro he <;> linear_combination he
  have hpredShift : ∀ r : ZMod q, 2 * r - anchor = t - 1 ↔ 2 * (r + 1) - anchor - 1 = t := by
    intro r
    constructor <;> intro he <;> linear_combination he
  have hcancel : (∑ r : ZMod q, if 2 * r - anchor - 1 = t - 1 then mass r else 0) =
      ∑ r : ZMod q, if 2 * r - anchor = t then mass r else 0 := by
    apply Finset.sum_congr rfl
    intro r _
    simp only [hpred r]
  have hshift : (∑ r : ZMod q, if 2 * r - anchor = t - 1 then mass r else 0) =
      ∑ r : ZMod q, if 2 * r - anchor - 1 = t then mass (r - 1) else 0 := by
    apply Fintype.sum_equiv (Equiv.addRight (1 : ZMod q))
    intro r
    change (if 2 * r - anchor = t - 1 then mass r else 0) =
      (if 2 * (r + 1) - anchor - 1 = t then mass (r + 1 - 1) else 0)
    simp only [add_sub_cancel_right, ← hpredShift r]
  have hsub : (∑ r : ZMod q, if 2 * r - anchor - 1 = t then mass r - mass (r - 1) else 0) =
      (∑ r : ZMod q, if 2 * r - anchor - 1 = t then mass r else 0) -
        ∑ r : ZMod q, if 2 * r - anchor - 1 = t then mass (r - 1) else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases he : 2 * r - anchor - 1 = t <;> simp only [he, ite_true, ite_false, sub_zero]
  have ht := h t
  have htprev := h (t - 1)
  simp only [← Finset.sum_div, Finset.sum_add_distrib] at ht htprev
  rw [hcancel, hshift] at htprev
  rw [hsub]
  linarith only [ht, htprev]

/-- The two binary transitions contract adjacent total variation by a factor of two. -/
theorem binaryStationary_variation_zero {q : ℕ} [NeZero q] {anchor : ZMod q}
    {mass : ZMod q → ℝ} (h : BinaryStationary q anchor mass) :
    (∑ t : ZMod q, |mass t - mass (t - 1)|) = 0 := by
  have hpoint : ∀ t : ZMod q, |mass t - mass (t - 1)| ≤
      (∑ r : ZMod q, if 2 * r - anchor - 1 = t then |mass r - mass (r - 1)| else 0) / 2 := by
    intro t
    rw [binaryStationary_difference h t, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have hsum := Finset.abs_sum_le_sum_abs
      (fun r : ZMod q => if 2 * r - anchor - 1 = t then mass r - mass (r - 1) else 0) Finset.univ
    simpa only [apply_ite abs, abs_zero] using hsum
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hpoint t)
  rw [← Finset.sum_div, Finset.sum_comm] at htotal
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at htotal
  have hnonneg : (0 : ℝ) ≤ ∑ t : ZMod q, |mass t - mass (t - 1)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

/-- Every real stationary vector for the binary residue transition is constant. -/
theorem binaryStationary_constant {q : ℕ} [NeZero q] {anchor : ZMod q}
    {mass : ZMod q → ℝ} (h : BinaryStationary q anchor mass) : ∀ r : ZMod q, mass r = mass 0 := by
  have hzero := binaryStationary_variation_zero h
  have hadj : ∀ t : ZMod q, mass t = mass (t - 1) := by
    intro t
    have hle := Finset.single_le_sum (s := Finset.univ)
      (fun s _ => abs_nonneg (mass s - mass (s - 1))) (Finset.mem_univ t)
    rw [hzero] at hle
    have he : mass t - mass (t - 1) = 0 := abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    linarith
  have hnat : ∀ n : ℕ, mass (n : ZMod q) = mass 0 := by
    intro n
    induction n with
    | zero => simp only [Nat.cast_zero]
    | succ n ih =>
      have hstep := hadj ((n : ZMod q) + 1)
      simp only [add_sub_cancel_right] at hstep
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] using hstep.trans ih
  intro r
  simpa only [ZMod.natCast_zmod_val] using hnat r.val

end Erdos197Density

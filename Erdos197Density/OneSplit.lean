import Erdos197Density.LayerColoring
import Erdos197Density.TranslationBounds

namespace Erdos197Density

open Filter
open scoped BigOperators

theorem PhasePartition.exists_long_leaf (G : PhasePartition) :
    ∃ a b : ℝ, G.IsLeaf a b ∧ 1 / (G.cuts.card : ℝ) ≤ b - a := by
  classical
  let m := G.cuts.card
  have hm : 0 < m := Finset.card_pos.mpr ⟨1, G.left_mem⟩
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let e := G.cuts.orderEmbOfFin rfl
  let f : ℕ → ℝ := fun i => e ⟨min i (m - 1), lt_of_le_of_lt (min_le_right _ _)
    (Nat.sub_lt hm (by omega))⟩
  have hf0 : f 0 = 1 := by
    change e ⟨0, _⟩ = 1
    rw [Finset.orderEmbOfFin_zero rfl hm]
    exact (Finset.min'_eq_iff _ _ _).mpr ⟨G.left_mem, fun b hb => (G.bounds b hb).1⟩
  have hfm : f m = 2 := by
    change e ⟨min m (m - 1), _⟩ = 2
    simp only [min_eq_right (Nat.sub_le _ _)]
    rw [Finset.orderEmbOfFin_last rfl hm]
    exact (Finset.max'_eq_iff _ _ _).mpr ⟨G.right_mem, fun b hb => (G.bounds b hb).2⟩
  have hsum : ∑ i ∈ Finset.range m, (f (i + 1) - f i) = 1 := by
    rw [Finset.sum_range_sub, hfm, hf0]
    norm_num
  have hsum_const : ∑ _i ∈ Finset.range m, (1 / (m : ℝ)) = 1 := by
    simp [hm.ne']
  obtain ⟨i, hi, hgap⟩ := Finset.exists_le_of_sum_le
    (Finset.nonempty_range_iff.mpr hm.ne') (hsum_const.trans hsum.symm).le
  have hi' : i + 1 < m := by
    by_contra h
    have him : m - 1 ≤ i := by omega
    have heq : f (i + 1) = f i := by simp [f, min_eq_right him,
      min_eq_right (by omega : m - 1 ≤ i + 1)]
    rw [heq, sub_self] at hgap
    exact (not_le_of_gt (one_div_pos.mpr hmR)) hgap
  have hi0 : i < m := by omega
  refine ⟨f i, f (i + 1), ?_, hgap⟩
  have hfi : f i = e ⟨i, hi0⟩ := by simp [f, min_eq_left (by omega : i ≤ m - 1)]
  have hfi1 : f (i + 1) = e ⟨i + 1, hi'⟩ := by
    simp [f, min_eq_left (by omega : i + 1 ≤ m - 1)]
  rw [hfi, hfi1]
  refine ⟨Finset.orderEmbOfFin_mem _ _ _, Finset.orderEmbOfFin_mem _ _ _,
    e.strictMono (by exact_mod_cast Nat.lt_succ_self i), ?_⟩
  intro c hc hic
  let j := (G.cuts.orderIsoOfFin rfl).symm ⟨c, hc⟩
  have hej : e j = c := by
    change ((G.cuts.orderIsoOfFin rfl) j : ℝ) = c
    simp [j]
  rw [← hej] at hic ⊢
  apply e.monotone
  have hij := e.lt_iff_lt.mp hic
  exact_mod_cast Nat.succ_le_of_lt hij

theorem one_split_card_bound (grids : ℕ → PhasePartition)
    (hzero : (grids 0).cuts = {1, 2})
    (hstep : ∀ k, (grids k).AtMostOneSplit (grids (k + 1))) (k : ℕ) :
    (grids k).cuts.card ≤ 2 * k + 2 := by
  classical
  induction k with
  | zero => simp [hzero]
  | succ k ih =>
    rcases hstep k with h | ⟨a, b, u, v, hleaf, hau, huv, hvb, h⟩
    · rw [h]
      omega
    · rw [h]
      have h₁ := Finset.card_insert_le u (insert v (grids k).cuts)
      have h₂ := Finset.card_insert_le v (grids k).cuts
      omega

theorem count_eq_of_absent_interval (S : Set ℕ) {u v : ℕ} (huv : u ≤ v)
    (habsent : ∀ n, u ≤ n → n ≤ v → n ∉ S) : count S u = count S v := by
  classical
  unfold count intervalCount
  congr 1
  ext n
  simp only [max_self, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hpos, hnu⟩, hnS⟩
    exact ⟨⟨hpos, hnu.trans huv⟩, hnS⟩
  · rintro ⟨⟨hpos, hnv⟩, hnS⟩
    refine ⟨⟨hpos, ?_⟩, hnS⟩
    by_contra h
    exact habsent n (by omega) hnv hnS

theorem principalDiscrepancy_gap (R B : Set ℕ) (u v : ℕ)
    (hcount : count R u = count R v ∨ count B u = count B v) :
    ∃ X, (X = u ∨ X = v) ∧
      ((v : ℝ) - u) / 4 ≤ principalDiscrepancy R B X := by
  have hsum : ((v : ℝ) - u) / 2 ≤
      principalDiscrepancy R B u + principalDiscrepancy R B v := by
    rcases hcount with h | h
    · have hu := le_trans (le_abs_self ((count R u : ℝ) - (u : ℝ) / 2))
        (le_max_left _ |(count B u : ℝ) - (u : ℝ) / 2|)
      have hv := le_trans (neg_le_abs ((count R v : ℝ) - (v : ℝ) / 2))
        (le_max_left _ |(count B v : ℝ) - (v : ℝ) / 2|)
      change _ ≤ principalDiscrepancy R B u at hu
      change _ ≤ principalDiscrepancy R B v at hv
      rw [h] at hu
      linarith
    · have hu := le_trans (le_abs_self ((count B u : ℝ) - (u : ℝ) / 2))
        (le_max_right |(count R u : ℝ) - (u : ℝ) / 2| _)
      have hv := le_trans (neg_le_abs ((count B v : ℝ) - (v : ℝ) / 2))
        (le_max_right |(count R v : ℝ) - (v : ℝ) / 2| _)
      change _ ≤ principalDiscrepancy R B u at hu
      change _ ≤ principalDiscrepancy R B v at hv
      rw [h] at hu
      linarith
  by_cases hu : ((v : ℝ) - u) / 4 ≤ principalDiscrepancy R B u
  · exact ⟨u, Or.inl rfl, hu⟩
  · exact ⟨v, Or.inr rfl, by linarith⟩

private theorem layer_growth (n : ℕ) : 8 * (n + 6 + 1) ≤ 2 ^ (n + 6) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 6 = (n + 6) + 1 by omega, pow_succ]
    omega

theorem one_split_layer_discrepancy (grids : ℕ → PhasePartition) (R B : Set ℕ)
    (hzero : (grids 0).cuts = {1, 2})
    (hstep : ∀ k, (grids k).AtMostOneSplit (grids (k + 1)))
    (hcolors : RetainsLayerColors grids R B) (k : ℕ)
    (hbig : 8 * (k + 1) ≤ 2 ^ k) :
    ∃ X : ℕ, 2 ^ k ≤ X ∧ X ≤ 2 ^ (k + 1) ∧
      (2 : ℝ) ^ k / (16 * (k + 1)) ≤ principalDiscrepancy R B X := by
  classical
  obtain ⟨a, b, hleaf, hleafLength⟩ := (grids k).exists_long_leaf
  have habounds := (grids k).bounds a hleaf.1
  have hbbounds := (grids k).bounds b hleaf.2.1
  have ha_nonneg : 0 ≤ a := by linarith
  have hb_nonneg : 0 ≤ b := by linarith
  have hcard := one_split_card_bound grids hzero hstep k
  have hcardpos : (0 : ℝ) < (grids k).cuts.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, (grids k).left_mem⟩)
  have hcardR : ((grids k).cuts.card : ℝ) ≤ 2 * (k + 1) := by exact_mod_cast hcard
  have hkpos : (0 : ℝ) < k + 1 := by positivity
  have hlength : 1 / (2 * (k + 1) : ℝ) ≤ b - a :=
    (one_div_le_one_div_of_le hcardpos hcardR).trans hleafLength
  have hlength' : (1 : ℝ) ≤ (b - a) * (2 * (k + 1)) :=
    (div_le_iff₀ (by positivity)).mp hlength
  let P : ℝ := 2 ^ k
  have hPpos : 0 < P := by dsimp [P]; positivity
  have hbigR : 8 * (k + 1 : ℝ) ≤ P := by
    dsimp [P]
    exact_mod_cast hbig
  have hscaled : P ≤ (P * b - P * a) * (2 * (k + 1)) := by
    nlinarith [mul_le_mul_of_nonneg_left hlength' hPpos.le]
  let u : ℕ := ⌈P * a⌉₊
  let v : ℕ := ⌈P * b⌉₊ - 1
  have hu_lo : P * a ≤ u := Nat.le_ceil _
  have hu_hi : (u : ℝ) < P * a + 1 := Nat.ceil_lt_add_one (by positivity)
  have hceilpos : 1 ≤ ⌈P * b⌉₊ := by
    apply Nat.succ_le_of_lt
    exact Nat.ceil_pos.mpr (mul_pos hPpos (by linarith))
  have hv_cast : (v : ℝ) = (⌈P * b⌉₊ : ℝ) - 1 := by
    exact_mod_cast Nat.cast_sub (R := ℝ) hceilpos
  have hv_lo : P * b - 1 ≤ (v : ℝ) := by
    rw [hv_cast]
    linarith [Nat.le_ceil (P * b)]
  have hv_hi : (v : ℝ) < P * b := by
    rw [hv_cast]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ P * b by positivity)]
  have hspan : P / (4 * (k + 1)) ≤ (v : ℝ) - u := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have huvR : (u : ℝ) ≤ v := by
    have hpositive : 0 < P / (4 * (k + 1)) := by positivity
    linarith
  have huv : u ≤ v := by exact_mod_cast huvR
  have hPu : (2 ^ k : ℕ) ≤ u := by
    have : P ≤ (u : ℝ) := by nlinarith [mul_le_mul_of_nonneg_left habounds.1 hPpos.le]
    dsimp [P] at this
    exact_mod_cast this
  have hvP : v ≤ (2 ^ (k + 1) : ℕ) := by
    have hupper : (v : ℝ) ≤ 2 * P := by
      nlinarith [mul_le_mul_of_nonneg_left hbbounds.2 hPpos.le]
    have heq : (2 : ℝ) ^ (k + 1) = 2 * P := by simp [P, pow_succ, mul_comm]
    rw [← heq] at hupper
    exact_mod_cast hupper
  have hcount : count R u = count R v ∨ count B u = count B v := by
    cases hc : (grids k).color a with
    | false =>
      left
      apply count_eq_of_absent_interval R huv
      intro n hun hnv hn
      have hlow : (2 : ℝ) ^ k * a ≤ n := hu_lo.trans (by exact_mod_cast hun)
      have hhigh : (n : ℝ) < 2 ^ k * b :=
        lt_of_le_of_lt (by exact_mod_cast hnv) hv_hi
      have := (hcolors.2.2 k a b n hleaf hlow hhigh).1 hn
      simp [hc] at this
    | true =>
      right
      apply count_eq_of_absent_interval B huv
      intro n hun hnv hn
      have hlow : (2 : ℝ) ^ k * a ≤ n := hu_lo.trans (by exact_mod_cast hun)
      have hhigh : (n : ℝ) < 2 ^ k * b :=
        lt_of_le_of_lt (by exact_mod_cast hnv) hv_hi
      have := (hcolors.2.2 k a b n hleaf hlow hhigh).2 hn
      simp [hc] at this
  obtain ⟨X, hX, hdisc⟩ := principalDiscrepancy_gap R B u v hcount
  have hXu : u ≤ X := by rcases hX with rfl | rfl <;> omega
  have hXv : X ≤ v := by rcases hX with rfl | rfl <;> omega
  refine ⟨X, hPu.trans hXu, hXv.trans hvP, ?_⟩
  calc
    (2 : ℝ) ^ k / (16 * (k + 1)) = (P / (4 * (k + 1))) / 4 := by
      dsimp [P]
      field_simp
      norm_num
    _ ≤ ((v : ℝ) - u) / 4 := by gcongr
    _ ≤ principalDiscrepancy R B X := hdisc

/-- At most one ternary split per layer forces errors of order `X / log X`. -/
theorem one_split_sharpness : OneSplitStatement := by
  intro grids R B hzero hstep hcolors
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / 64, by positivity, frequently_atTop.mpr ?_⟩
  intro M
  let k := M + 6
  have hk : 6 ≤ k := by omega
  have hbig : 8 * (k + 1) ≤ 2 ^ k := layer_growth M
  obtain ⟨X, hXlo, hXhi, hdisc⟩ :=
    one_split_layer_discrepancy grids R B hzero hstep hcolors k hbig
  have hXM : M ≤ X := by omega
  have hXtwo : 2 ≤ X := by omega
  refine ⟨X, hXM, hXtwo, le_trans ?_ hdisc⟩
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hPpos : (0 : ℝ) < 2 ^ k := by positivity
  have hXloR : (2 : ℝ) ^ k ≤ X := by exact_mod_cast hXlo
  have hXhiR : (X : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
    have h : (X : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hXhi
    simpa [pow_succ, mul_comm] using h
  have hloglower : (k : ℝ) * Real.log 2 ≤ Real.log X := by
    simpa [Real.log_pow] using Real.log_le_log hPpos hXloR
  have hloglower' : ((k : ℝ) + 1) * Real.log 2 / 2 ≤ Real.log X := by
    nlinarith
  have hdenpos : (0 : ℝ) < ((k : ℝ) + 1) * Real.log 2 / 2 := by positivity
  have hfrac : (X : ℝ) / Real.log X ≤
      (2 * (2 : ℝ) ^ k) / (((k : ℝ) + 1) * Real.log 2 / 2) :=
    div_le_div₀ (by positivity) hXhiR hdenpos hloglower'
  calc
    Real.log 2 / 64 * ((X : ℝ) / Real.log X) ≤
        Real.log 2 / 64 * ((2 * (2 : ℝ) ^ k) /
          (((k : ℝ) + 1) * Real.log 2 / 2)) := by gcongr
    _ = (2 : ℝ) ^ k / (16 * (k + 1)) := by
      field_simp
      norm_num

theorem one_split_sharpness_translated (grids : ℕ → PhasePartition) (R B : Set ℕ)
    (hzero : (grids 0).cuts = {1, 2})
    (hstep : ∀ k, (grids k).AtMostOneSplit (grids (k + 1)))
    (hcolors : RetainsLayerColors grids R B) (shift : ℕ) :
    OmegaDiscrepancy (translateToPositive R shift) (translateToPositive B shift) := by
  have h : OmegaDiscrepancy R B := one_split_sharpness grids R B hzero hstep hcolors
  exact h.translate shift

end Erdos197Density

import Erdos197Density.Residues
import Erdos197Density.Counting

namespace Erdos197Density
namespace DyadicSummation

open Classical
open scoped BigOperators

/-- The geometric weight with one inverse logarithmic factor is summable uniformly. -/
theorem sum_pow_div_succ (K : ℕ) :
    ∑ j ∈ Finset.range K, (2 : ℝ) ^ j / (j + 1 : ℕ) ≤
      4 * (2 : ℝ) ^ K / (K + 1 : ℕ) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    by_cases hK : K = 0
    · subst K; norm_num
    · have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
      rw [Finset.sum_range_succ]
      calc
        _ ≤ 4 * (2 : ℝ) ^ K / (K + 1 : ℕ) + (2 : ℝ) ^ K / (K + 1 : ℕ) := by linarith
        _ = 5 * (2 : ℝ) ^ K / (K + 1 : ℕ) := by ring
        _ ≤ 4 * (2 : ℝ) ^ (K + 1) / (K + 1 + 1 : ℕ) := by
          push_cast
          rw [pow_succ]
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          nlinarith [show (0 : ℝ) < 2 ^ K by positivity]

noncomputable def initialResidueCount (S : Set ℕ) (Y d a : ℕ) : ℕ :=
  ((Finset.Ico 1 Y).filter (fun n => n ∈ S ∧ n % d = a % d)).card

theorem initialResidueCount_split (S : Set ℕ) (k X d a : ℕ) (hX : 2 ^ k ≤ X) :
    initialResidueCount S X d a = initialResidueCount S (2 ^ k) d a +
      layerResidueCount S k X d a := by
  classical
  unfold initialResidueCount layerResidueCount
  have heq := Finset.Ico_union_Ico_eq_Ico (Nat.one_le_two_pow (n := k)) hX
  rw [← heq, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive 1 (2 ^ k) X)

theorem initialResidueCount_eq_residueCount (S : Set ℕ) (X d a : ℕ) :
    initialResidueCount S (X + 1) d a = residueCount S X d a := by
  simp [initialResidueCount, residueCount, count, intervalCount, Finset.Ico_add_one_right_eq_Icc]

/-- Sum any family of layer discrepancy bounds, including the final partial layer. -/
theorem initial_discrepancy_le_sum (S : Set ℕ) (d a L X : ℕ) (E : ℕ → ℝ) (rate : ℝ)
    (hE : ∀ k Y, 2 ^ k ≤ Y → Y ≤ 2 ^ (k + 1) →
      |(layerResidueCount S k Y d a : ℝ) - ((Y : ℝ) - (2 : ℝ) ^ k) * rate| ≤ E k)
    (hXlo : 2 ^ L ≤ X) (hXhi : X ≤ 2 ^ (L + 1)) :
    |(initialResidueCount S X d a : ℝ) - ((X : ℝ) - 1) * rate| ≤
      ∑ k ∈ Finset.range (L + 1), E k := by
  have hfull : ∀ K, |(initialResidueCount S (2 ^ K) d a : ℝ) -
      ((2 : ℝ) ^ K - 1) * rate| ≤ ∑ k ∈ Finset.range K, E k := by
    intro K
    induction K with
    | zero => simp [initialResidueCount]
    | succ K ih =>
      have hsplit := initialResidueCount_split S K (2 ^ (K + 1)) d a
        (Nat.pow_le_pow_right (by decide) (by omega))
      have hsplitR : (initialResidueCount S (2 ^ (K + 1)) d a : ℝ) =
          initialResidueCount S (2 ^ K) d a + layerResidueCount S K (2 ^ (K + 1)) d a := by
        exact_mod_cast hsplit
      have hlocal := hE K (2 ^ (K + 1)) (Nat.pow_le_pow_right (by decide) (by omega)) le_rfl
      push_cast at hlocal
      rw [hsplitR, Finset.sum_range_succ]
      calc
        _ = |((initialResidueCount S (2 ^ K) d a : ℝ) - ((2 : ℝ) ^ K - 1) * rate) +
            ((layerResidueCount S K (2 ^ (K + 1)) d a : ℝ) -
              ((2 : ℝ) ^ (K + 1) - (2 : ℝ) ^ K) * rate)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add ih hlocal)
  have hsplitR : (initialResidueCount S X d a : ℝ) =
      initialResidueCount S (2 ^ L) d a + layerResidueCount S L X d a := by
    exact_mod_cast initialResidueCount_split S L X d a hXlo
  rw [hsplitR, Finset.sum_range_succ]
  calc
    _ = |((initialResidueCount S (2 ^ L) d a : ℝ) - ((2 : ℝ) ^ L - 1) * rate) +
        ((layerResidueCount S L X d a : ℝ) - ((X : ℝ) - (2 : ℝ) ^ L) * rate)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hfull L) (hE L X hXlo hXhi))

theorem layer_discrepancy_le_pow (S : Set ℕ) (k Y d a : ℕ) (rate : ℝ)
    (hrate : 0 ≤ rate) (hrate' : rate ≤ 1) (hYlo : 2 ^ k ≤ Y) (hYhi : Y ≤ 2 ^ (k + 1)) :
    |(layerResidueCount S k Y d a : ℝ) - ((Y : ℝ) - (2 : ℝ) ^ k) * rate| ≤ (2 : ℝ) ^ k := by
  have hcountNat : layerResidueCount S k Y d a ≤ Y - 2 ^ k :=
    (Finset.card_filter_le _ _).trans_eq (Nat.card_Ico _ _)
  have hcount : (layerResidueCount S k Y d a : ℝ) ≤ (Y : ℝ) - (2 : ℝ) ^ k := by
    exact_mod_cast (show layerResidueCount S k Y d a ≤ Y - 2 ^ k from hcountNat)
  have hYloR : (2 : ℝ) ^ k ≤ Y := by exact_mod_cast hYlo
  have hYhiR : (Y : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
    have h : (Y : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hYhi
    simpa only [pow_succ, mul_comm] using h
  have htarget0 := mul_nonneg (sub_nonneg.mpr hYloR) hrate
  have htarget1 := mul_le_mul_of_nonneg_left hrate' (sub_nonneg.mpr hYloR)
  apply abs_le.mpr
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (layerResidueCount S k Y d a)]

theorem sum_weighted_bound (L d : ℕ) (hd : 0 < d) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∑ k ∈ Finset.range (L + 1),
      (A * (2 : ℝ) ^ k / ((d : ℝ) * (k + 1 : ℕ)) + B * (k + 1)) ≤
        8 * A * (2 : ℝ) ^ L / ((d : ℝ) * (L + 1)) + B * (L + 1) ^ 2 := by
  have hsum := sum_pow_div_succ (L + 1)
  have hlinear : ∑ k ∈ Finset.range (L + 1), ((k : ℝ) + 1) ≤ ((L : ℝ) + 1) ^ 2 := by
    calc
      _ ≤ ∑ _k ∈ Finset.range (L + 1), ((L : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro k hk
        have h := Finset.mem_range.mp hk
        have hR : (k : ℝ) ≤ L := by exact_mod_cast (by omega : k ≤ L)
        linarith
      _ = _ := by simp; ring
  have heq : ∑ k ∈ Finset.range (L + 1),
      (A * (2 : ℝ) ^ k / ((d : ℝ) * (k + 1 : ℕ)) + B * (k + 1)) =
        (A / d) * (∑ k ∈ Finset.range (L + 1), (2 : ℝ) ^ k / (k + 1 : ℕ)) +
          B * ∑ k ∈ Finset.range (L + 1), ((k : ℝ) + 1) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [heq]
  have hmain := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ A / d by positivity)
  have hmain' : (A / d) * (4 * (2 : ℝ) ^ (L + 1) / (L + 1 + 1 : ℕ)) ≤
      8 * A * (2 : ℝ) ^ L / ((d : ℝ) * (L + 1)) := by
    push_cast
    rw [pow_succ]
    have hden := div_le_div_of_nonneg_left (show 0 ≤ 8 * A * (2 : ℝ) ^ L by positivity)
      (show (0 : ℝ) < L + 1 by positivity) (show (L : ℝ) + 1 ≤ L + 1 + 1 by linarith)
    calc
      _ = (8 * A * (2 : ℝ) ^ L / ((L : ℝ) + 1 + 1)) / d := by ring
      _ ≤ (8 * A * (2 : ℝ) ^ L / ((L : ℝ) + 1)) / d :=
        div_le_div_of_nonneg_right hden (Nat.cast_nonneg d)
      _ = _ := by field_simp
  exact add_le_add (hmain.trans hmain') (mul_le_mul_of_nonneg_left hlinear hB)

theorem log_layer_comparison (X : ℕ) (hX : 2 ≤ X) :
    1 ≤ Nat.log 2 X ∧ (2 : ℝ) ^ (Nat.log 2 X) ≤ X ∧
      Real.log X ≤ (Nat.log 2 X + 1 : ℝ) * Real.log 2 ∧
      (Nat.log 2 X + 1 : ℝ) ≤ (2 / Real.log 2) * Real.log X := by
  have hL : 1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) (by simpa using hX)
  have hP : (2 : ℝ) ^ (Nat.log 2 X) ≤ X := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloglo : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log X := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log 2 X) hP
    simpa only [Real.log_pow] using h
  have hupper : (X : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 X + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le
  have hloghi := Real.log_le_log hXpos hupper
  rw [Real.log_pow] at hloghi
  push_cast at hloghi
  refine ⟨hL, hP, hloghi, ?_⟩
  have hLR : (1 : ℝ) ≤ Nat.log 2 X := by exact_mod_cast hL
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hl2).mpr
  nlinarith

theorem residue_discrepancy_of_weighted_layers (S : Set ℕ) (d a : ℕ) (hd : 0 < d)
    (A B rate : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hE : ∀ k Y, 2 ^ k ≤ Y → Y ≤ 2 ^ (k + 1) →
      |(layerResidueCount S k Y d a : ℝ) - ((Y : ℝ) - (2 : ℝ) ^ k) * rate| ≤
        A * (2 : ℝ) ^ k / ((d : ℝ) * (k + 1 : ℕ)) + B * (k + 1))
    (X : ℕ) (hX : 2 ≤ X) :
    |(residueCount S X d a : ℝ) - (X : ℝ) * rate| ≤
      (8 * A * Real.log 2) * ((X : ℝ) / ((d : ℝ) * Real.log X)) +
        (4 * B / (Real.log 2) ^ 2) * (Real.log X) ^ 2 := by
  let L := Nat.log 2 X
  have hXlo : 2 ^ L ≤ X + 1 := (Nat.pow_log_le_self 2 (by omega : X ≠ 0)).trans (by omega)
  have hXhi : X + 1 ≤ 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) X
  have hsum := initial_discrepancy_le_sum S d a L (X + 1)
    (fun k => A * (2 : ℝ) ^ k / ((d : ℝ) * (k + 1 : ℕ)) + B * (k + 1)) rate hE hXlo hXhi
  rw [initialResidueCount_eq_residueCount] at hsum
  push_cast at hsum
  simp only [add_sub_cancel_right] at hsum
  have hweighted := sum_weighted_bound L d hd A B hA hB
  push_cast at hweighted
  have hmain := hsum.trans hweighted
  obtain ⟨hL, hP, hloghi, hLhi⟩ := log_layer_comparison X hX
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlX : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hden : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hfrac : (2 : ℝ) ^ L / ((d : ℝ) * (L + 1)) ≤
      Real.log 2 * ((X : ℝ) / ((d : ℝ) * Real.log X)) := by
    apply (div_le_iff₀ (mul_pos hdR hden)).mpr
    have hlog : Real.log X ≤ ((L : ℝ) + 1) * Real.log 2 := hloghi
    have hm := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) X)
    have hp := mul_le_mul_of_nonneg_right hP hlX.le
    have h : (2 : ℝ) ^ L * Real.log X ≤ X * (((L : ℝ) + 1) * Real.log 2) := hp.trans hm
    have heq : Real.log 2 * ((X : ℝ) / ((d : ℝ) * Real.log X)) * ((d : ℝ) * (L + 1)) =
        (X * (((L : ℝ) + 1) * Real.log 2)) / Real.log X := by
      field_simp
    rw [heq]
    exact (le_div_iff₀ hlX).mpr h
  have hsquare : ((L : ℝ) + 1) ^ 2 ≤ (4 / (Real.log 2) ^ 2) * (Real.log X) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ L + 1) hLhi 2
    calc
      _ ≤ ((2 / Real.log 2) * Real.log X) ^ 2 := hsq
      _ = _ := by ring
  have hmain' := add_le_add (mul_le_mul_of_nonneg_left hfrac (show 0 ≤ 8 * A by positivity))
    (mul_le_mul_of_nonneg_left hsquare hB)
  have heq : 8 * A * ((2 : ℝ) ^ L / ((d : ℝ) * (L + 1))) =
      8 * A * (2 : ℝ) ^ L / ((d : ℝ) * (L + 1)) := by ring
  rw [heq] at hmain'
  have hfinal := hmain.trans hmain'
  convert hfinal using 1; ring

theorem prefix_discrepancy_of_layer_bound (S : Set ℕ) (rate C : ℝ) (K : ℕ)
    (hrate : 0 ≤ rate) (hrate' : rate ≤ 1) (hC : 0 < C)
    (hlayer : ∀ k ≥ K, ∀ Y, 2 ^ k ≤ Y → Y ≤ 2 ^ (k + 1) →
      |(layerResidueCount S k Y 1 0 : ℝ) - ((Y : ℝ) - (2 : ℝ) ^ k) * rate| ≤
        C * (2 : ℝ) ^ k / k) :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, 2 ≤ X →
      |(count S X : ℝ) - (X : ℝ) * rate| ≤ D * ((X : ℝ) / Real.log X) := by
  let A : ℝ := 2 * C + K + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hE : ∀ k Y, 2 ^ k ≤ Y → Y ≤ 2 ^ (k + 1) →
      |(layerResidueCount S k Y 1 0 : ℝ) - ((Y : ℝ) - (2 : ℝ) ^ k) * rate| ≤
        A * (2 : ℝ) ^ k / ((1 : ℝ) * (k + 1 : ℕ)) + 0 * (k + 1) := by
    intro k Y hYlo hYhi
    simp only [one_mul, zero_mul, add_zero]
    by_cases hk : K ≤ k ∧ 0 < k
    · have hlocal := hlayer k hk.1 Y hYlo hYhi
      have hfrac : C * (2 : ℝ) ^ k / k ≤ A * (2 : ℝ) ^ k / (k + 1 : ℕ) := by
        apply (div_le_div_iff₀ (by exact_mod_cast hk.2) (by positivity)).mpr
        have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk.2
        have hbudget : C * ((k : ℝ) + 1) ≤ A * k := by dsimp [A]; nlinarith
        have hm := mul_le_mul_of_nonneg_right hbudget (show (0 : ℝ) ≤ 2 ^ k by positivity)
        push_cast
        nlinarith
      exact hlocal.trans hfrac
    · have hkK : k ≤ K := by omega
      have hcrude := layer_discrepancy_le_pow S k Y 1 0 rate hrate hrate' hYlo hYhi
      have hbudget : (k + 1 : ℕ) ≤ A := by
        have hkR : (k : ℝ) ≤ K := by exact_mod_cast hkK
        dsimp [A]
        push_cast
        linarith
      apply hcrude.trans
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℕ))).mpr
      nlinarith [show (0 : ℝ) < 2 ^ k by positivity]
  refine ⟨8 * A * Real.log 2, by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)], ?_⟩
  intro X hX
  have h := residue_discrepancy_of_weighted_layers S 1 0 (by decide) A 0 rate hA.le (by norm_num)
    (by simpa only [Nat.cast_one] using hE) X hX
  have hres : residueCount S X 1 0 = count S X := by
    unfold residueCount
    congr 1
    ext n
    simp only [Set.mem_ofPred_eq, Nat.mod_one, and_true]
  rw [hres] at h
  simpa only [Nat.cast_one, one_mul, zero_mul, mul_zero, zero_div, add_zero] using h

theorem sparseCountEstimate_of_layer_bound (S : Set ℕ)
    (h : ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ Y,
      2 ^ k ≤ Y → Y ≤ 2 ^ (k + 1) →
      (layerResidueCount S k Y 1 0 : ℝ) ≤ C * (2 : ℝ) ^ k / k) : SparseCountEstimate S := by
  obtain ⟨C, hC, K, hK⟩ := h
  have hlocal : ∀ k ≥ K, ∀ Y, 2 ^ k ≤ Y → Y ≤ 2 ^ (k + 1) →
      |(layerResidueCount S k Y 1 0 : ℝ) - ((Y : ℝ) - (2 : ℝ) ^ k) * 0| ≤
        C * (2 : ℝ) ^ k / k := by
    intro k hk Y hlo hhi
    simpa only [mul_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hK k hk Y hlo hhi
  obtain ⟨D, hD, hbound⟩ := prefix_discrepancy_of_layer_bound S 0 C K (by norm_num) (by norm_num) hC hlocal
  refine ⟨D, hD, ?_⟩
  intro X hX
  simpa only [mul_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hbound X hX

theorem halfCountEstimate_of_layer_bound (S : Set ℕ)
    (h : ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ Y,
      2 ^ k ≤ Y → Y ≤ 2 ^ (k + 1) →
      |(layerResidueCount S k Y 1 0 : ℝ) - ((Y : ℝ) - (2 : ℝ) ^ k) / 2| ≤
        C * (2 : ℝ) ^ k / k) : HalfCountEstimate S := by
  obtain ⟨C, hC, K, hK⟩ := h
  have hlocal : ∀ k ≥ K, ∀ Y, 2 ^ k ≤ Y → Y ≤ 2 ^ (k + 1) →
      |(layerResidueCount S k Y 1 0 : ℝ) - ((Y : ℝ) - (2 : ℝ) ^ k) * (1 / 2)| ≤
        C * (2 : ℝ) ^ k / k := by
    intro k hk Y hlo hhi
    simpa only [div_eq_mul_inv, one_div, one_mul] using hK k hk Y hlo hhi
  obtain ⟨D, hD, hbound⟩ := prefix_discrepancy_of_layer_bound S (1 / 2) C K
    (by norm_num) (by norm_num) hC hlocal
  refine ⟨D, hD, ?_⟩
  intro X hX
  simpa only [div_eq_mul_inv, one_div, one_mul] using hbound X hX

theorem oddResidueEstimate_of_layer_bound (S : Set ℕ)
    (h : ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ Y d a : ℕ,
      Odd d → 2 ^ k ≤ Y → Y ≤ 2 ^ (k + 1) →
      |(layerResidueCount S k Y d a : ℝ) - ((Y : ℝ) - (2 : ℝ) ^ k) / (2 * d)| ≤
        A * (2 : ℝ) ^ k / ((d : ℝ) * k) + B * k) : OddResidueEstimate S := by
  obtain ⟨A, B, hA, hB, K, hK⟩ := h
  let A' : ℝ := 2 * A
  let B' : ℝ := B + (2 : ℝ) ^ K
  have hA' : 0 < A' := by dsimp [A']; positivity
  have hB' : 0 < B' := by dsimp [B']; positivity
  let U : ℝ := 8 * A' * Real.log 2
  let V : ℝ := 4 * B' / (Real.log 2) ^ 2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hU : 0 < U := by dsimp [U]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  refine ⟨U + V, by positivity, ?_⟩
  intro X d a hX hd
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd.pos
  have hE : ∀ k Y, 2 ^ k ≤ Y → Y ≤ 2 ^ (k + 1) →
      |(layerResidueCount S k Y d a : ℝ) - ((Y : ℝ) - (2 : ℝ) ^ k) * (1 / (2 * d))| ≤
        A' * (2 : ℝ) ^ k / ((d : ℝ) * (k + 1 : ℕ)) + B' * (k + 1) := by
    intro k Y hYlo hYhi
    by_cases hk : K ≤ k ∧ 0 < k
    · have hlocal := hK k hk.1 Y d a hd hYlo hYhi
      have hfrac : A * (2 : ℝ) ^ k / ((d : ℝ) * k) ≤
          A' * (2 : ℝ) ^ k / ((d : ℝ) * (k + 1 : ℕ)) := by
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hk.2
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk.2
        have hb : A * ((k : ℝ) + 1) ≤ A' * k := by dsimp [A']; nlinarith
        have hm := mul_le_mul_of_nonneg_right hb (show 0 ≤ (2 : ℝ) ^ k * d by positivity)
        push_cast
        nlinarith
      have hpoly : B * (k : ℝ) ≤ B' * (k + 1) := by
        dsimp [B']
        nlinarith [show (0 : ℝ) < 2 ^ K by positivity, Nat.cast_nonneg (α := ℝ) k]
      have heq : ((Y : ℝ) - (2 : ℝ) ^ k) * (1 / (2 * d)) =
          ((Y : ℝ) - (2 : ℝ) ^ k) / (2 * d) := by ring
      rw [heq]
      linarith
    · have hkK : k ≤ K := by omega
      have hrate0 : (0 : ℝ) ≤ 1 / (2 * d) := by positivity
      have hrate1 : (1 : ℝ) / (2 * d) ≤ 1 := by
        apply (div_le_one (by positivity)).mpr
        linarith
      have hcrude := layer_discrepancy_le_pow S k Y d a (1 / (2 * d)) hrate0 hrate1 hYlo hYhi
      have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkK
      have hpoly : (2 : ℝ) ^ k ≤ B' * (k + 1) := by
        dsimp [B']
        have hk0 := Nat.cast_nonneg (α := ℝ) k
        nlinarith [show (0 : ℝ) ≤ 2 ^ K by positivity]
      have hmain0 : 0 ≤ A' * (2 : ℝ) ^ k / ((d : ℝ) * (k + 1 : ℕ)) := by positivity
      linarith
  have hbound := residue_discrepancy_of_weighted_layers S d a hd.pos A' B' (1 / (2 * d))
    hA'.le hB'.le hE X hX
  have htarget : (X : ℝ) * (1 / (2 * d)) = (X : ℝ) / (2 * d) := by ring
  rw [htarget] at hbound
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hfirst : 0 ≤ (X : ℝ) / ((d : ℝ) * Real.log X) := by
    positivity
  have hsecond : 0 ≤ (Real.log X) ^ 2 := sq_nonneg _
  change _ ≤ (U + V) * ((X : ℝ) / ((d : ℝ) * Real.log X) + (Real.log X) ^ 2)
  change _ ≤ U * ((X : ℝ) / ((d : ℝ) * Real.log X)) + V * (Real.log X) ^ 2 at hbound
  nlinarith

theorem square_le_two_pow (k : ℕ) (hk : 4 ≤ k) : (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := by
  have h : ∀ n : ℕ, (n + 4) ^ 2 ≤ 2 ^ (n + 4) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show n + 1 + 4 = (n + 4) + 1 by omega, pow_succ (2 : ℕ) (n + 4)]
      have hscaled := Nat.mul_le_mul_left 2 ih
      have heq : 2 * (n + 4) ^ 2 = (n + 4 + 1) ^ 2 + (n ^ 2 + 6 * n + 7) := by ring
      omega
  have hnat := h (k - 4)
  rw [Nat.sub_add_cancel hk] at hnat
  exact_mod_cast hnat

end DyadicSummation
end Erdos197Density

import Erdos197Density.PairCounts

/-! Exact fair-mark pair counts and their residue-fraction lower bounds. -/

namespace Erdos197Density.Rows

open Filter
open scoped Topology BigOperators
open Classical

private def residueClass (n q r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val % q = r)

private def fairOne : Option Bool → ℚ
  | none => 1 / 2
  | some true => 1
  | some false => 0

private theorem fairOne_sum {n : ℕ} (w : Row n) (q r : ℕ) :
    (∑ i ∈ residueClass n q r, fairOne (w i)) =
      (residueOptionCount w q r (some true) : ℚ) +
        (residueOptionCount w q r none : ℚ) / 2 := by
  have hp : ∀ a : Option Bool, fairOne a =
      (if a = some true then 1 else 0) + (if a = none then 1 else 0) / 2 := by
    intro a
    cases a with
    | none => norm_num [fairOne]
    | some b => cases b <;> norm_num [fairOne]
  simp_rw [hp, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_boole]
  simp only [residueClass, residueOptionCount, Finset.filter_filter]

private theorem deterministic_class_double_sum {n : ℕ} (f : Fin n → Bool) (q r : ℕ) :
    (2 : ℚ) * residueMarkCount f q r true * residueMarkCount f q r false =
      ∑ i ∈ residueClass n q r, ∑ j ∈ residueClass n q r,
        if f i = f j then 0 else 1 := by
  have hp : ∀ a b : Bool, (if a = b then (0 : ℚ) else 1) =
      (if a = true then 1 else 0) * (if b = false then 1 else 0) +
        (if a = false then 1 else 0) * (if b = true then 1 else 0) := by
    intro a b
    cases a <;> cases b <;> norm_num
  simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole]
  simp only [residueClass, residueMarkCount, Finset.filter_filter]
  ring

private theorem expected_pair_fairOne {n : ℕ} (w : Row n) (i j : Fin n) :
    (𝔼 f : Fin n → Bool, if fill w f i = fill w f j then (0 : ℚ) else 1) =
      fairOne (w i) + fairOne (w j) - 2 * fairOne (w i) * fairOne (w j) -
        (if i = j then if w i = none then 1 / 2 else 0 else 0) := by
  by_cases hij : i = j
  · subst j
    cases hi : w i with
    | none => norm_num [fairOne]
    | some b => cases b <;> norm_num [fairOne]
  · have hp := expected_pair w i j hij
    simp only [hij, ite_false]
    cases hi : w i with
    | none =>
      cases hj : w j with
      | none => simp [hi, hj, pairScore, fairOne] at hp ⊢; linarith
      | some b => cases b <;> simp [hi, hj, pairScore, fairOne] at hp ⊢ <;> linarith
    | some a =>
      cases hj : w j with
      | none => cases a <;> simp [hi, hj, pairScore, fairOne] at hp ⊢ <;> linarith
      | some b => cases a <;> cases b <;> simp [hi, hj, pairScore, fairOne] at hp ⊢ <;> linarith

private theorem expected_class_product {n : ℕ} (w : Row n) (q r : ℕ) :
    (𝔼 f : Fin n → Bool,
      (residueMarkCount (fill w f) q r true : ℚ) * residueMarkCount (fill w f) q r false) =
      ((residueOptionCount w q r (some true) : ℚ) + residueOptionCount w q r none / 2) *
        ((opportunityCount n q r : ℚ) -
          ((residueOptionCount w q r (some true) : ℚ) + residueOptionCount w q r none / 2)) -
            (residueOptionCount w q r none : ℚ) / 4 := by
  let C := residueClass n q r
  let A : ℚ := ∑ i ∈ C, fairOne (w i)
  have hdouble : (2 : ℚ) * (𝔼 f : Fin n → Bool,
      (residueMarkCount (fill w f) q r true : ℚ) * residueMarkCount (fill w f) q r false) =
      ∑ i ∈ C, ∑ j ∈ C,
        (fairOne (w i) + fairOne (w j) - 2 * fairOne (w i) * fairOne (w j) -
          (if i = j then if w i = none then 1 / 2 else 0 else 0)) := by
    rw [Finset.mul_expect]
    conv_lhs => arg 2; ext f; rw [← mul_assoc, deterministic_class_double_sum]
    rw [Finset.expect_sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.expect_sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    exact expected_pair_fairOne w i j
  have hdiag : (∑ i ∈ C, ∑ j ∈ C,
      (if i = j then if w i = none then (1 / 2 : ℚ) else 0 else 0)) =
      (residueOptionCount w q r none : ℚ) / 2 := by
    have hinner : ∀ i ∈ C, (∑ j ∈ C,
        (if i = j then if w i = none then (1 / 2 : ℚ) else 0 else 0)) =
        (if w i = none then 1 else 0) / 2 := by
      intro i hi
      rw [Finset.sum_ite_eq]
      simp only [hi, ite_true]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_div, Finset.sum_boole]
    simp only [C, residueClass, residueOptionCount, Finset.filter_filter]
  have hquad : (∑ i ∈ C, ∑ j ∈ C,
      (fairOne (w i) + fairOne (w j) - 2 * fairOne (w i) * fairOne (w j))) =
        2 * A * ((C.card : ℚ) - A) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    change (C.card : ℚ) * A + (C.card : ℚ) * A - 2 * A * A = _
    ring
  simp_rw [Finset.sum_sub_distrib] at hdouble hquad
  rw [hquad, hdiag] at hdouble
  have hA := fairOne_sum w q r
  change A = _ at hA
  have hcard : C.card = opportunityCount n q r := rfl
  rw [hA, hcard] at hdouble
  linarith

/-- The exact fair-mark identity, including the independent-hole variance correction. -/
theorem sum_expectedDiscordance_eq_fair_products {n : ℕ} (w : Row n) (q : ℕ) (hq : 0 < q) :
    (∑ d ∈ Finset.Icc 1 (n / q), (expectedDiscordance w (q * d) : ℝ)) =
      ∑ r ∈ Finset.range q,
        (expectedOneCount w q r * ((opportunityCount n q r : ℝ) - expectedOneCount w q r) -
          (residueOptionCount w q r none : ℝ) / 4) := by
  have he : (∑ d ∈ Finset.Icc 1 (n / q), expectedDiscordance w (q * d)) =
      𝔼 f : Fin n → Bool,
        ((∑ d ∈ Finset.Icc 1 (n / q), disagreements (fill w f) (q * d)) : ℚ) := by
    rw [Finset.expect_sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    exact expectedDiscordance_eq_expectation w (q * d)
      (Nat.mul_pos hq (by have := (Finset.mem_Icc.mp hd).1; omega))
  have hdet : ∀ f : Fin n → Bool,
      ((∑ d ∈ Finset.Icc 1 (n / q), disagreements (fill w f) (q * d)) : ℚ) =
        ∑ r ∈ Finset.range q,
          (residueMarkCount (fill w f) q r true : ℚ) * residueMarkCount (fill w f) q r false := by
    intro f
    exact_mod_cast sum_disagreements_eq_class_products (fill w f) q hq
  simp_rw [hdet] at he
  rw [Finset.expect_sum_comm] at he
  simp_rw [expected_class_product] at he
  dsimp only [expectedOneCount]
  have heReal := congrArg (fun x : ℚ => (x : ℝ)) he
  push_cast at heReal
  exact heReal

theorem normalizedPairCount_eq_fair_products {n : ℕ} (w : Row n) (q : ℕ) (hq : 0 < q) :
    normalizedPairCount w q = (2 * q : ℝ) / (n : ℝ) ^ 2 *
      ∑ r ∈ Finset.range q,
        (expectedOneCount w q r * ((opportunityCount n q r : ℝ) - expectedOneCount w q r) -
          (residueOptionCount w q r none : ℝ) / 4) := by
  rw [normalizedPairCount, sum_expectedDiscordance_eq_fair_products w q hq]

theorem residueOptionCount_partition {n : ℕ} (w : Row n) (q r : ℕ) :
    residueOptionCount w q r (some true) + residueOptionCount w q r (some false) +
      residueOptionCount w q r none = opportunityCount n q r := by
  unfold residueOptionCount opportunityCount
  simp_rw [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hr : i.val % q = r
  · cases hw : w i with
    | none => simp [hr]
    | some b => cases b <;> simp [hr]
  · simp [hr]

theorem expectedOneCount_nonneg {n : ℕ} (w : Row n) (q r : ℕ) :
    0 ≤ expectedOneCount w q r := by unfold expectedOneCount; positivity

theorem expectedOneCount_le {n : ℕ} (w : Row n) (q r : ℕ) :
    expectedOneCount w q r ≤ opportunityCount n q r := by
  have hh := residueOptionCount_partition w q r
  have hhReal : (residueOptionCount w q r (some true) : ℝ) +
      residueOptionCount w q r (some false) + residueOptionCount w q r none =
        opportunityCount n q r := by exact_mod_cast hh
  unfold expectedOneCount
  have hhole : (0 : ℝ) ≤ residueOptionCount w q r none := by positivity
  have hzero : (0 : ℝ) ≤ residueOptionCount w q r (some false) := by positivity
  linarith

theorem expectedResidueFraction_nonneg {n : ℕ} (w : Row n) (q r : ℕ) :
    0 ≤ expectedResidueFraction w q r :=
  div_nonneg (expectedOneCount_nonneg w q r) (Nat.cast_nonneg _)

theorem expectedResidueFraction_le_one {n : ℕ} (w : Row n) (q r : ℕ) :
    expectedResidueFraction w q r ≤ 1 :=
  div_le_one_of_le₀ (expectedOneCount_le w q r) (Nat.cast_nonneg _)

theorem expectedResidueFraction_mul_opportunity {n : ℕ} (w : Row n) (q r : ℕ) :
    (opportunityCount n q r : ℝ) * expectedResidueFraction w q r = expectedOneCount w q r := by
  by_cases hn : opportunityCount n q r = 0
  · have ha : expectedOneCount w q r = 0 := by
      have := expectedOneCount_le w q r
      simp only [hn, Nat.cast_zero] at this
      exact le_antisymm this (expectedOneCount_nonneg w q r)
    simp [expectedResidueFraction, hn, ha]
  · unfold expectedResidueFraction
    exact mul_div_cancel₀ _ (by exact_mod_cast hn)

theorem sum_opportunityCount (n q : ℕ) (hq : 0 < q) :
    (∑ r ∈ Finset.range q, opportunityCount n q r) = n := by
  have hh := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin n)) (Finset.range q) (fun i => i.val % q)
  have hall : {i ∈ (Finset.univ : Finset (Fin n)) | i.val % q ∈ Finset.range q} = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact iff_true_intro (Nat.mod_lt _ hq)
  simpa only [opportunityCount, hall, Finset.card_univ, Fintype.card_fin] using hh

theorem sum_residueOptionCount {n : ℕ} (w : Row n) (q : ℕ) (mark : Option Bool) (hq : 0 < q) :
    (∑ r ∈ Finset.range q, residueOptionCount w q r mark) =
      (Finset.univ.filter (fun i => w i = mark)).card := by
  have hh := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ.filter (fun i => w i = mark)) (Finset.range q) (fun i => i.val % q)
  have hall : {i ∈ Finset.univ.filter (fun i => w i = mark) | i.val % q ∈ Finset.range q} =
      Finset.univ.filter (fun i => w i = mark) := by
    apply Finset.filter_true_of_mem
    intro i hi
    exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
  rw [hall] at hh
  simpa only [residueOptionCount, Finset.filter_filter, and_comm] using hh

/-- Fair residue fractions bounded away from zero and one force many discordant pairs. -/
theorem normalizedPairCount_lower {n : ℕ} (w : Row n) (q : ℕ) (hq : 0 < q) (hn : 0 < n)
    (t : ℝ) (ht : 0 ≤ t) (htop : t ≤ 1 / 2)
    (hfrac : ∀ r < q, t ≤ expectedResidueFraction w q r ∧ expectedResidueFraction w q r ≤ 1 - t) :
    2 * t * (1 - t) - (q : ℝ) / (2 * n) ≤ normalizedPairCount w q := by
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hq
  have htprod : 0 ≤ t * (1 - t) := mul_nonneg ht (by linarith)
  have hprod : ∀ r ∈ Finset.range q,
      t * (1 - t) * (opportunityCount n q r : ℝ) ^ 2 ≤
        expectedOneCount w q r * ((opportunityCount n q r : ℝ) - expectedOneCount w q r) := by
    intro r hr
    obtain ⟨hl, hu⟩ := hfrac r (Finset.mem_range.mp hr)
    have hbase : t * (1 - t) ≤ expectedResidueFraction w q r * (1 - expectedResidueFraction w q r) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
    have hmul := mul_le_mul_of_nonneg_left hbase (sq_nonneg (opportunityCount n q r : ℝ))
    have hrewrite := expectedResidueFraction_mul_opportunity w q r
    calc
      t * (1 - t) * (opportunityCount n q r : ℝ) ^ 2 ≤
          (opportunityCount n q r : ℝ) ^ 2 * expectedResidueFraction w q r *
            (1 - expectedResidueFraction w q r) := by nlinarith only [hmul]
      _ = expectedOneCount w q r * ((opportunityCount n q r : ℝ) - expectedOneCount w q r) := by
        rw [← hrewrite]
        ring
  have hsum := Finset.sum_le_sum hprod
  rw [← Finset.mul_sum] at hsum
  have hcounts : (∑ r ∈ Finset.range q, (opportunityCount n q r : ℝ)) = n := by
    exact_mod_cast sum_opportunityCount n q hq
  have hsquares := sq_sum_le_card_mul_sum_sq (s := Finset.range q)
    (f := fun r => (opportunityCount n q r : ℝ))
  rw [hcounts, Finset.card_range] at hsquares
  have hholes : (∑ r ∈ Finset.range q, (residueOptionCount w q r none : ℝ)) = holeCount w := by
    exact_mod_cast sum_residueOptionCount w q none hq
  have hholeBound : (holeCount w : ℝ) ≤ n := by
    have hh : holeCount w ≤ n := by
      simpa only [holeCount, Finset.card_univ, Fintype.card_fin] using
        (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => w i = none))
    exact_mod_cast hh
  rw [normalizedPairCount_eq_fair_products w q hq, Finset.sum_sub_distrib,
    ← Finset.sum_div, hholes, div_mul_eq_mul_div]
  apply (le_div_iff₀ (sq_pos_of_pos hnReal)).mpr
  have hscale := mul_le_mul_of_nonneg_left hsum hqReal.le
  have hcauchy := mul_le_mul_of_nonneg_left hsquares htprod
  have hhole := mul_le_mul_of_nonneg_left hholeBound hqReal.le
  have hcancel : (2 * t * (1 - t) - (q : ℝ) / (2 * n)) * (n : ℝ) ^ 2 =
      2 * t * (1 - t) * (n : ℝ) ^ 2 - q * n / 2 := by
    field_simp
  rw [hcancel]
  nlinarith only [hscale, hcauchy, hhole]

/-- Fixed-modulus fair fractions in `[t,1-t]+o(1)` give the asymptotic pair lower bound. -/
theorem eventually_normalizedPairCount_lower {length : ℕ → ℕ}
    (w : ∀ i, Row (length i)) (q : ℕ) (hq : 0 < q)
    (hlength : Tendsto length atTop atTop) (t : ℝ) (ht : 0 < t) (htop : t ≤ 1 / 2)
    (error : ℕ → ℝ) (herror : Tendsto error atTop (nhds 0))
    (hfrac : ∀ᶠ i in atTop, ∀ r < q,
      t - error i ≤ expectedResidueFraction (w i) q r ∧
        expectedResidueFraction (w i) q r ≤ 1 - t + error i) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      2 * t * (1 - t) - ε ≤ normalizedPairCount (w i) q := by
  have hlengthReal : Tendsto (fun i => (length i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hlength
  have hcorrection : Tendsto (fun i => (q : ℝ) / (2 * length i)) atTop (nhds 0) := by
    simpa only [div_div] using hlengthReal.const_div_atTop ((q : ℝ) / 2)
  have habs : Tendsto (fun i => |error i|) atTop (nhds (0 : ℝ)) := by
    simpa only [abs_zero] using herror.abs
  have htseq : Tendsto (fun i => t - |error i|) atTop (nhds t) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub habs
  have hlower : Tendsto (fun i => 2 * (t - |error i|) * (1 - (t - |error i|)) -
      (q : ℝ) / (2 * length i)) atTop (nhds (2 * t * (1 - t))) := by
    simpa only [sub_zero] using ((htseq.const_mul 2).mul (tendsto_const_nhds.sub htseq)).sub hcorrection
  have hbound : ∀ᶠ i in atTop,
      2 * (t - |error i|) * (1 - (t - |error i|)) - (q : ℝ) / (2 * length i) ≤
        normalizedPairCount (w i) q := by
    filter_upwards [hlength.eventually (eventually_gt_atTop 0),
      habs.eventually (Iio_mem_nhds ht), hfrac] with i hn he hf
    apply normalizedPairCount_lower (w i) q hq hn (t - |error i|) (by linarith)
      (by linarith [abs_nonneg (error i)])
    intro r hr
    obtain ⟨hlo, hup⟩ := hf r hr
    constructor <;> linarith [le_abs_self (error i)]
  intro ε hε
  have hevent := hlower.eventually (Ioi_mem_nhds (show
    2 * t * (1 - t) - ε < 2 * t * (1 - t) by linarith))
  filter_upwards [hevent, hbound] with i hi hb
  exact hi.le.trans hb

theorem opportunityCount_close (n q r : ℕ) (hq : 0 < q) (hr : r < q) :
    |(q : ℝ) * opportunityCount n q r - n| ≤ q := by
  have hnat : q * opportunityCount n q r ≤ n + q ∧ n ≤ q * opportunityCount n q r + q := by
    rw [opportunityCount_eq n q r hq hr]
    by_cases hrn : r < n
    · simp only [hrn, ite_true, Nat.mul_add, Nat.mul_one]
      have hsum := Nat.mod_add_div (n - 1 - r) q
      have hmod := Nat.mod_lt (n - 1 - r) hq
      omega
    · simp only [hrn, ite_false, Nat.mul_zero]
      omega
  have h₁ : (q : ℝ) * opportunityCount n q r ≤ n + q := by exact_mod_cast hnat.1
  have h₂ : (n : ℝ) ≤ q * opportunityCount n q r + q := by exact_mod_cast hnat.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem normalizedPairCount_eq_weighted_fractions {n : ℕ} (w : Row n) (q : ℕ) (hq : 0 < q) :
    normalizedPairCount w q = (2 * q : ℝ) / (n : ℝ) ^ 2 *
      ((∑ r ∈ Finset.range q, (opportunityCount n q r : ℝ) ^ 2 * expectedResidueFraction w q r *
        (1 - expectedResidueFraction w q r)) - (holeCount w : ℝ) / 4) := by
  rw [normalizedPairCount_eq_fair_products w q hq, Finset.sum_sub_distrib, ← Finset.sum_div]
  have hholes : (∑ r ∈ Finset.range q, (residueOptionCount w q r none : ℝ)) = holeCount w := by
    exact_mod_cast sum_residueOptionCount w q none hq
  rw [hholes]
  congr 2
  apply Finset.sum_congr rfl
  intro r hr
  rw [← expectedResidueFraction_mul_opportunity w q r]
  ring

private theorem fraction_term_error {n q a : ℝ} (hn : 0 < n) (hq : 0 < q)
    (hqn : q ≤ n) (ha : 0 ≤ a) (hclose : |q * a - n| ≤ q) {p : ℝ}
    (hp : 0 ≤ p) (hple : p ≤ 1) :
    |(2 * q / n ^ 2) * a ^ 2 * p * (1 - p) - (2 / q) * p * (1 - p)| ≤ 3 / (2 * n) := by
  have hupper : q * a ≤ 2 * n := by have := (abs_le.mp hclose).2; linarith
  have hsum : |q * a + n| ≤ 3 * n := by
    rw [abs_of_nonneg (add_nonneg (mul_nonneg hq.le ha) hn.le)]
    linarith
  have hsquare : |(q * a) ^ 2 - n ^ 2| ≤ 3 * n * q := by
    rw [show (q * a) ^ 2 - n ^ 2 = (q * a - n) * (q * a + n) by ring, abs_mul]
    have hh := mul_le_mul hclose hsum (abs_nonneg _) hq.le
    nlinarith only [hh]
  have hvar : 0 ≤ p * (1 - p) := mul_nonneg hp (sub_nonneg.mpr hple)
  have hvarTop : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hcoeff : 0 ≤ (2 / (q * n ^ 2)) := by positivity
  have heq : (2 * q / n ^ 2) * a ^ 2 * p * (1 - p) - (2 / q) * p * (1 - p) =
      (2 / (q * n ^ 2)) * (p * (1 - p)) * ((q * a) ^ 2 - n ^ 2) := by
    field_simp
  rw [heq, abs_mul, abs_of_nonneg (mul_nonneg hcoeff hvar)]
  calc
    2 / (q * n ^ 2) * (p * (1 - p)) * |(q * a) ^ 2 - n ^ 2| ≤
        2 / (q * n ^ 2) * (1 / 4) * (3 * n * q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hvarTop hcoeff) hsquare
        (abs_nonneg _) (by positivity)
    _ = 3 / (2 * n) := by field_simp; norm_num

/-- Uniform `O(q/n)` form of the fair-mark residue identity. -/
theorem normalizedPairCount_fraction_error {n : ℕ} (w : Row n) (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) :
    |normalizedPairCount w q - (1 / (q : ℝ)) *
      (∑ r ∈ Finset.range q, 2 * expectedResidueFraction w q r * (1 - expectedResidueFraction w q r))| ≤
        2 * q / n := by
  have hn : 0 < n := hq.trans_le hqn
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hq
  have hqnReal : (q : ℝ) ≤ n := by exact_mod_cast hqn
  let c : ℝ := (2 * q : ℝ) / (n : ℝ) ^ 2
  let V : ℕ → ℝ := fun r => expectedResidueFraction w q r * (1 - expectedResidueFraction w q r)
  let D : ℕ → ℝ := fun r => c * (opportunityCount n q r : ℝ) ^ 2 * V r - (2 / q) * V r
  have hD : ∀ r ∈ Finset.range q, |D r| ≤ 3 / (2 * n) := by
    intro r hr
    simpa only [D, c, V, mul_assoc] using fraction_term_error hnReal hqReal hqnReal
      (Nat.cast_nonneg (opportunityCount n q r)) (opportunityCount_close n q r hq (Finset.mem_range.mp hr))
        (expectedResidueFraction_nonneg w q r) (expectedResidueFraction_le_one w q r)
  have hDsum : |∑ r ∈ Finset.range q, D r| ≤ (q : ℝ) * (3 / (2 * n)) := by
    calc
      _ ≤ ∑ r ∈ Finset.range q, |D r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range q, (3 : ℝ) / (2 * n) := Finset.sum_le_sum hD
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hholes : (holeCount w : ℝ) ≤ n := by
    have hh : holeCount w ≤ n := by
      simpa only [holeCount, Finset.card_univ, Fintype.card_fin] using
        (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => w i = none))
    exact_mod_cast hh
  have hcharge : c * ((holeCount w : ℝ) / 4) ≤ (q : ℝ) / (2 * n) := by
    have hh := mul_le_mul_of_nonneg_left hholes (show 0 ≤ c / 4 by dsimp [c]; positivity)
    have hcancel : (c / 4) * n = (q : ℝ) / (2 * n) := by
      dsimp [c]
      field_simp; norm_num
    rw [hcancel] at hh
    convert hh using 1 <;> ring
  have heq : normalizedPairCount w q - (1 / (q : ℝ)) *
      (∑ r ∈ Finset.range q, 2 * expectedResidueFraction w q r * (1 - expectedResidueFraction w q r)) =
        (∑ r ∈ Finset.range q, D r) - c * ((holeCount w : ℝ) / 4) := by
    have hs : (1 / (q : ℝ)) *
        (∑ r ∈ Finset.range q, 2 * expectedResidueFraction w q r * (1 - expectedResidueFraction w q r)) =
        (2 / (q : ℝ)) * ∑ r ∈ Finset.range q, V r := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      dsimp [V]
      ring
    rw [normalizedPairCount_eq_weighted_fractions w q hq, hs]
    simp only [mul_assoc]
    change c * ((∑ r ∈ Finset.range q, (opportunityCount n q r : ℝ) ^ 2 * V r) -
      (holeCount w : ℝ) / 4) - (2 / (q : ℝ)) * (∑ r ∈ Finset.range q, V r) =
        (∑ r ∈ Finset.range q, (c * (opportunityCount n q r : ℝ) ^ 2 * V r - (2 / q) * V r)) -
          c * ((holeCount w : ℝ) / 4)
    simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, mul_assoc]
    ring
  have hcharge_nonneg : 0 ≤ c * ((holeCount w : ℝ) / 4) := by
    dsimp [c]
    positivity
  rw [heq]
  calc
    _ ≤ |∑ r ∈ Finset.range q, D r| + |c * ((holeCount w : ℝ) / 4)| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (∑ r ∈ Finset.range q, D r)
        (-(c * ((holeCount w : ℝ) / 4)))
    _ ≤ (q : ℝ) * (3 / (2 * n)) + q / (2 * n) := by
      rw [abs_of_nonneg hcharge_nonneg]
      exact add_le_add hDsum hcharge
    _ = 2 * q / n := by ring

end Erdos197Density.Rows

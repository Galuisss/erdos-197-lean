import Erdos197Density.DifferenceProfiles

open scoped BigOperators

namespace Erdos197Density.Rows

private def discordantPairs {n : ℕ} (f : Fin n → Bool) (q : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ p.1.val % q = p.2.val % q ∧ f p.1 ≠ f p.2)

private def gapDiscordantPairs {n : ℕ} (f : Fin n → Bool) (gap : ℕ) : Finset (Fin n × Fin n) :=
  (pairs n gap).filter (fun p => f p.1 ≠ f p.2)

private theorem disagreements_eq_card {n : ℕ} (f : Fin n → Bool) (gap : ℕ) :
    disagreements f gap = (gapDiscordantPairs f gap).card := by
  rw [gapDiscordantPairs, Finset.card_filter]
  unfold disagreements
  apply Finset.sum_congr rfl
  intro p _
  by_cases he : f p.1 = f p.2 <;> simp [he]

private theorem gap_index_exists {n q : ℕ} (hq : 0 < q) (p : Fin n × Fin n) :
    (∃ d ∈ Finset.Icc 1 (n / q), p.1.val + q * d = p.2.val) ↔
      p.1 < p.2 ∧ p.1.val % q = p.2.val % q := by
  constructor
  · rintro ⟨d, hd, he⟩
    obtain ⟨hd₁, _⟩ := Finset.mem_Icc.mp hd
    constructor
    · change p.1.val < p.2.val
      have hmul := Nat.mul_le_mul_left q hd₁
      omega
    · rw [← he]
      simp
  · rintro ⟨hlt, hmod⟩
    have hp : p.1.val < p.2.val := hlt
    have hdvd : q ∣ p.2.val - p.1.val := (Nat.modEq_iff_dvd' hp.le).mp hmod
    obtain ⟨d, hd⟩ := hdvd
    refine ⟨d, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · by_contra h
      have : d = 0 := by omega
      rw [this, Nat.mul_zero] at hd
      omega
    · apply (Nat.le_div_iff_mul_le hq).mpr
      have hp₂ := p.2.isLt
      have hsub := Nat.sub_add_cancel hp.le
      nlinarith only [hd, hp₂, hsub]
    · omega

/-- Summing positive difference counts is exactly counting discordant congruent pairs. -/
private theorem sum_disagreements_eq_card {n : ℕ} (f : Fin n → Bool) (q : ℕ) (hq : 0 < q) :
    (∑ d ∈ Finset.Icc 1 (n / q), disagreements f (q * d)) = (discordantPairs f q).card := by
  have hdisjoint : Set.PairwiseDisjoint (Finset.Icc 1 (n / q) : Set ℕ)
      (fun d => gapDiscordantPairs f (q * d)) := by
    intro d hd e he hde
    apply Finset.disjoint_left.mpr
    intro p hpd hpe
    have hdp := (Finset.mem_filter.mp (Finset.mem_filter.mp hpd).1).2
    have hep := (Finset.mem_filter.mp (Finset.mem_filter.mp hpe).1).2
    have heq : q * d = q * e := by omega
    exact hde (Nat.eq_of_mul_eq_mul_left hq heq)
  have hunion : (Finset.Icc 1 (n / q)).biUnion (fun d => gapDiscordantPairs f (q * d)) =
      discordantPairs f q := by
    ext p
    simp only [Finset.mem_biUnion, gapDiscordantPairs, discordantPairs,
      Finset.mem_filter, Finset.mem_univ, true_and, pairs]
    constructor
    · rintro ⟨d, hd, he, hne⟩
      obtain ⟨hp, hm⟩ := (gap_index_exists hq p).mp ⟨d, hd, he⟩
      exact ⟨hp, hm, hne⟩
    · rintro ⟨hp, hm, hne⟩
      obtain ⟨d, hd, he⟩ := (gap_index_exists hq p).mpr ⟨hp, hm⟩
      exact ⟨d, hd, he, hne⟩
  rw [← hunion, Finset.card_biUnion hdisjoint]
  exact Finset.sum_congr rfl fun d _ => disagreements_eq_card f (q * d)

end Erdos197Density.Rows

namespace Erdos197Density.Rows

private def markedPairs {n : ℕ} (f : Fin n → Bool) (q : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1.val % q = p.2.val % q ∧ f p.1 = true ∧ f p.2 = false)

private def orientPair {n : ℕ} (f : Fin n → Bool) (p : Fin n × Fin n) : Fin n × Fin n :=
  if f p.1 = true then p else p.swap

private theorem discordantPairs_card_eq_markedPairs {n : ℕ} (f : Fin n → Bool) (q : ℕ) :
    (discordantPairs f q).card = (markedPairs f q).card := by
  apply Finset.card_bij (fun p _ => orientPair f p)
  · intro p hp
    obtain ⟨_, hlt, hmod, hne⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    cases h₁ : f p.1 <;> cases h₂ : f p.2 <;>
      simp_all [orientPair]
  · intro p hp p' hp' he
    have hlt := (Finset.mem_filter.mp hp).2.1
    have hlt' := (Finset.mem_filter.mp hp').2.1
    cases h₁ : f p.1 <;> cases h₂ : f p'.1
    · simpa only [orientPair, h₁, h₂, Bool.false_eq_true, ite_false, Prod.swap_inj] using he
    · have he₁ := congrArg (fun p : Fin n × Fin n => p.1.val) he
      have he₂ := congrArg (fun p : Fin n × Fin n => p.2.val) he
      simp only [orientPair, h₁, h₂, Bool.false_eq_true, ite_false, ite_true, Prod.fst_swap, Prod.snd_swap] at he₁ he₂
      change p.1.val < p.2.val at hlt
      change p'.1.val < p'.2.val at hlt'
      omega
    · have he₁ := congrArg (fun p : Fin n × Fin n => p.1.val) he
      have he₂ := congrArg (fun p : Fin n × Fin n => p.2.val) he
      simp only [orientPair, h₁, h₂, Bool.false_eq_true, ite_false, ite_true, Prod.fst_swap, Prod.snd_swap] at he₁ he₂
      change p.1.val < p.2.val at hlt
      change p'.1.val < p'.2.val at hlt'
      omega
    · simpa only [orientPair, h₁, h₂, ite_true] using he
  · intro p hp
    obtain ⟨_, hmod, htrue, hfalse⟩ := Finset.mem_filter.mp hp
    by_cases hlt : p.1 < p.2
    · refine ⟨p, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, hlt, hmod, by simp only [htrue, hfalse]; decide⟩
      · simp only [orientPair, htrue, ite_true]
    · have hlt' : p.2 < p.1 := by
        have hne : p.1 ≠ p.2 := by intro he; rw [he, hfalse] at htrue; contradiction
        exact lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
      refine ⟨p.swap, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, hlt', hmod.symm, by simp only [Prod.fst_swap, Prod.snd_swap, htrue, hfalse]; decide⟩
      · simp only [orientPair, Prod.fst_swap, hfalse, Bool.false_eq_true, ite_false, Prod.swap_swap]

private def classMarks {n : ℕ} (f : Fin n → Bool) (q r : ℕ) (mark : Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val % q = r ∧ f i = mark)

/-- A difference sum is the sum of the products of the two mark counts in each residue class. -/
theorem sum_disagreements_eq_class_products {n : ℕ} (f : Fin n → Bool) (q : ℕ) (hq : 0 < q) :
    (∑ d ∈ Finset.Icc 1 (n / q), disagreements f (q * d)) =
      ∑ r ∈ Finset.range q,
        residueMarkCount f q r true * residueMarkCount f q r false := by
  rw [sum_disagreements_eq_card f q hq, discordantPairs_card_eq_markedPairs]
  have hfiber := Finset.sum_card_fiberwise_eq_card_filter
    (markedPairs f q) (Finset.range q) (fun p => p.1.val % q)
  have hall : {p ∈ markedPairs f q | p.1.val % q ∈ Finset.range q} = markedPairs f q := by
    apply Finset.filter_true_of_mem
    intro p _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
  rw [hall] at hfiber
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro r hr
  change {p ∈ markedPairs f q | p.1.val % q = r}.card =
    (classMarks f q r true).card * (classMarks f q r false).card
  rw [← Finset.card_product]
  congr 1
  ext p
  simp only [Finset.mem_filter, markedPairs, classMarks, Finset.mem_univ, true_and, Finset.mem_product]
  aesop

end Erdos197Density.Rows

namespace Erdos197Density.Rows

private def classPoints (n q r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val % q = r)

theorem opportunityCount_eq (n q r : ℕ) (hq : 0 < q) (hr : r < q) :
    opportunityCount n q r = if r < n then (n - 1 - r) / q + 1 else 0 := by
  change (classPoints n q r).card = _
  split_ifs with hrn
  · have hbound : ∀ k, k < (n - 1 - r) / q + 1 ↔ r + q * k < n := by
      intro k
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hq, Nat.mul_comm]
      omega
    symm
    calc
      (n - 1 - r) / q + 1 = (Finset.range ((n - 1 - r) / q + 1)).card := (Finset.card_range _).symm
      _ = (classPoints n q r).card := by
        apply Finset.card_bij (fun k hk => (⟨r + q * k, (hbound k).mp (Finset.mem_range.mp hk)⟩ : Fin n))
        · intro k hk
          simp only [classPoints, Finset.mem_filter, Finset.mem_univ, true_and]
          simp [Nat.mod_eq_of_lt hr]
        · intro k hk l hl he
          have he' := congrArg Fin.val he
          exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he')
        · intro i hi
          have himod : i.val % q = r := (Finset.mem_filter.mp hi).2
          have he : r + q * (i.val / q) = i.val := by
            simpa only [himod] using Nat.mod_add_div i.val q
          refine ⟨i.val / q, Finset.mem_range.mpr ((hbound _).mpr ?_), ?_⟩
          · rw [he]
            exact i.isLt
          · exact Fin.ext he
  · apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro i _ himod
    have hmodle := Nat.mod_le i.val q
    have hin := i.isLt
    omega

end Erdos197Density.Rows

namespace Erdos197Density.Rows

theorem opportunityCount_children_balanced (n q r : ℕ) (hq : 0 < q) (hr : r < q) :
    opportunityCount n (2 * q) (r + q) ≤ opportunityCount n (2 * q) r ∧
      opportunityCount n (2 * q) r ≤ opportunityCount n (2 * q) (r + q) + 1 := by
  have h2q : 0 < 2 * q := by omega
  rw [opportunityCount_eq n (2 * q) r h2q (by omega),
    opportunityCount_eq n (2 * q) (r + q) h2q (by omega)]
  by_cases hrn : r < n
  · by_cases hrqn : r + q < n
    · simp only [hrn, hrqn, ite_true]
      have hlower := Nat.div_le_div_right (c := 2 * q) (show n - 1 - (r + q) ≤ n - 1 - r by omega)
      have hupper := Nat.div_le_div_right (c := 2 * q) (show n - 1 - r ≤ n - 1 - (r + q) + 2 * q by omega)
      rw [Nat.add_div_right _ h2q] at hupper
      omega
    · simp only [hrn, hrqn, ite_true, ite_false]
      have hz : (n - 1 - r) / (2 * q) = 0 := Nat.div_eq_of_lt (by omega)
      omega
  · have hrqn : ¬ r + q < n := by omega
    simp [hrn, hrqn]

private theorem mod_doubling_iff (i q r : ℕ) (hq : 0 < q) (hr : r < q) :
    i % q = r ↔ i % (2 * q) = r ∨ i % (2 * q) = r + q := by
  have hbase := Nat.mod_mul_left_mod i 2 q
  constructor
  · intro hi
    have hlt : i % (2 * q) < 2 * q := Nat.mod_lt i (by omega)
    have hdiv : i % (2 * q) / q < 2 :=
      (Nat.div_lt_iff_lt_mul hq).mpr (by simpa only [Nat.mul_comm] using hlt)
    have hsum := Nat.mod_add_div (i % (2 * q)) q
    rw [hbase, hi] at hsum
    have h01 : ∀ k : ℕ, k < 2 → k = 0 ∨ k = 1 := by
      intro k hk
      omega
    obtain he | he := h01 _ hdiv
    · rw [he, Nat.mul_zero, Nat.add_zero] at hsum
      exact Or.inl hsum.symm
    · rw [he, Nat.mul_one] at hsum
      exact Or.inr hsum.symm
  · intro hi
    rw [← hbase]
    rcases hi with he | he
    · rw [he, Nat.mod_eq_of_lt hr]
    · rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

theorem residueMarkCount_children {n : ℕ} (f : Fin n → Bool) (q r : ℕ) (mark : Bool)
    (hq : 0 < q) (hr : r < q) :
    residueMarkCount f q r mark =
      residueMarkCount f (2 * q) r mark + residueMarkCount f (2 * q) (r + q) mark := by
  unfold residueMarkCount
  have heq : Finset.univ.filter (fun i : Fin n => i.val % q = r ∧ f i = mark) =
      Finset.univ.filter (fun i : Fin n => i.val % (2 * q) = r ∧ f i = mark) ∪
      Finset.univ.filter (fun i : Fin n => i.val % (2 * q) = r + q ∧ f i = mark) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [mod_doubling_iff i.val q r hq hr]
    tauto
  rw [heq]
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro i hi hi'
  have h₀ := (Finset.mem_filter.mp hi).2.1
  have h₁ := (Finset.mem_filter.mp hi').2.1
  omega

theorem residueMarkCount_add (n q r : ℕ) (f : Fin n → Bool) :
    residueMarkCount f q r true + residueMarkCount f q r false = opportunityCount n q r := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun i : Fin n => i.val % q = r)) (fun i => f i = true)
  simpa only [residueMarkCount, opportunityCount, Finset.filter_filter, Bool.not_eq_true] using h

end Erdos197Density.Rows

namespace Erdos197Density.Rows

private theorem balanced_mark_products (s₀ t₀ s₁ t₁ : ℕ)
    (h₁ : s₁ + t₁ ≤ s₀ + t₀) (h₂ : s₀ + t₀ ≤ s₁ + t₁ + 1) :
    2 * (s₀ * t₀ + s₁ * t₁) ≤ (s₀ + s₁) * (t₀ + t₁) := by
  rcases le_or_gt s₀ s₁ with hs | hs
  · have ht : t₁ ≤ t₀ := by omega
    have hp : (0 : ℤ) ≤ ((s₁ : ℤ) - s₀) * ((t₀ : ℤ) - t₁) :=
      mul_nonneg (by omega) (by omega)
    exact_mod_cast (show (2 : ℤ) * ((s₀ : ℤ) * t₀ + (s₁ : ℤ) * t₁) ≤
      ((s₀ : ℤ) + s₁) * ((t₀ : ℤ) + t₁) by nlinarith only [hp])
  · have ht : t₀ ≤ t₁ := by omega
    have hp : (0 : ℤ) ≤ ((s₀ : ℤ) - s₁) * ((t₁ : ℤ) - t₀) :=
      mul_nonneg (by omega) (by omega)
    exact_mod_cast (show (2 : ℤ) * ((s₀ : ℤ) * t₀ + (s₁ : ℤ) * t₁) ≤
      ((s₀ : ℤ) + s₁) * ((t₀ : ℤ) + t₁) by nlinarith only [hp])

/-- Coarsening a dyadic modulus increases the appropriately normalized deterministic pair count. -/
theorem sum_disagreements_dyadic_mono {n : ℕ} (f : Fin n → Bool) (q : ℕ) (hq : 0 < q) :
    2 * (∑ d ∈ Finset.Icc 1 (n / (2 * q)), disagreements f (2 * q * d)) ≤
      ∑ d ∈ Finset.Icc 1 (n / q), disagreements f (q * d) := by
  rw [sum_disagreements_eq_class_products f (2 * q) (by omega),
    sum_disagreements_eq_class_products f q hq]
  rw [show 2 * q = q + q by omega, Finset.sum_range_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hrange
  have hr := Finset.mem_range.mp hrange
  rw [residueMarkCount_children f q r true hq hr, residueMarkCount_children f q r false hq hr]
  rw [← two_mul q, Nat.add_comm q r]
  apply balanced_mark_products
  · simpa only [residueMarkCount_add] using (opportunityCount_children_balanced n q r hq hr).1
  · simpa only [residueMarkCount_add] using (opportunityCount_children_balanced n q r hq hr).2

end Erdos197Density.Rows

namespace Erdos197Density.Rows

theorem expectedDiscordance_eq_expectation {n : ℕ} (w : Row n) (gap : ℕ) (hgap : 0 < gap) :
    expectedDiscordance w gap = 𝔼 f : Fin n → Bool, (disagreements (fill w f) gap : ℚ) := by
  have he : expectedDiscordance w gap = (score w gap : ℚ) / 2 := by
    by_cases hlt : gap < n
    · simp only [expectedDiscordance, hgap, hlt, and_self, ite_true]
    · have hzero : score w gap = 0 := by
        have hs := score_le_twice_length w gap
        have hle : n ≤ gap := by omega
        rw [Nat.sub_eq_zero_of_le hle, Nat.mul_zero] at hs
        omega
      simp only [expectedDiscordance, hlt, and_false, ite_false, hzero, Nat.cast_zero, zero_div]
  rw [he, score_eq_twice_expectation w gap hgap]
  ring

private theorem sum_expectedDiscordance_eq_expectation {n : ℕ} (w : Row n) (q : ℕ) (hq : 0 < q) :
    (∑ d ∈ Finset.Icc 1 (n / q), expectedDiscordance w (q * d)) =
      𝔼 f : Fin n → Bool, ((∑ d ∈ Finset.Icc 1 (n / q), disagreements (fill w f) (q * d)) : ℚ) := by
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  exact expectedDiscordance_eq_expectation w (q * d)
    (Nat.mul_pos hq (by have := (Finset.mem_Icc.mp hd).1; omega))

theorem sum_expectedDiscordance_dyadic_mono {n : ℕ} (w : Row n) (q : ℕ) (hq : 0 < q) :
    2 * (∑ d ∈ Finset.Icc 1 (n / (2 * q)), expectedDiscordance w (2 * q * d)) ≤
      ∑ d ∈ Finset.Icc 1 (n / q), expectedDiscordance w (q * d) := by
  rw [sum_expectedDiscordance_eq_expectation w (2 * q) (by omega),
    sum_expectedDiscordance_eq_expectation w q hq, Finset.mul_expect]
  apply Finset.expect_le_expect
  intro f _
  exact_mod_cast sum_disagreements_dyadic_mono (fill w f) q hq

/-- Dyadic coarsening increases the normalized expected count, with no rounding error. -/
theorem normalizedPairCount_dyadic_mono {n : ℕ} (w : Row n) (q : ℕ) (hq : 0 < q) :
    normalizedPairCount w (2 * q) ≤ normalizedPairCount w q := by
  have hrat := sum_expectedDiscordance_dyadic_mono w q hq
  have hreal : (2 : ℝ) *
      (∑ d ∈ Finset.Icc 1 (n / (2 * q)), (expectedDiscordance w (2 * q * d) : ℝ)) ≤
        ∑ d ∈ Finset.Icc 1 (n / q), (expectedDiscordance w (q * d) : ℝ) := by
    exact_mod_cast hrat
  have hp := mul_le_mul_of_nonneg_left hreal (show (0 : ℝ) ≤ (2 * q : ℝ) / (n : ℝ) ^ 2 by positivity)
  unfold normalizedPairCount
  push_cast
  convert hp using 1
  ring

end Erdos197Density.Rows

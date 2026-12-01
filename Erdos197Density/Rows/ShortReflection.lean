import Erdos197Density.Rows.ShortBoolean

/-! Odd-reflection clauses that expose comparison components to the SAT checker. -/

namespace Erdos197Density.Rows

open scoped BigOperators

def shortAny : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n + 1, p => shortAny n p || p n

theorem shortAny_false (n : ℕ) (p : ℕ → Bool) :
    shortAny n p = false ↔ ∀ i, i < n → p i = false := by
  induction n with
  | zero => simp [shortAny]
  | succ n ih =>
    rw [shortAny, Bool.or_eq_false_iff, ih]
    constructor
    · rintro ⟨hl, hr⟩ i hi
      by_cases he : i = n
      · simpa only [he] using hr
      · exact hl i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

def shortOrder (comparisons : ℕ → ℕ → Bool) (x y : ℕ) : Bool :=
  if x < y then comparisons x y else !comparisons y x

theorem shortOrder_rank {S : Set ℕ} {rank : ℕ → ℕ} (ha : Admissible S rank)
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    shortOrder (fun x y => decide (rank x < rank y)) x y = decide (rank x < rank y) := by
  have hrank : rank x ≠ rank y := fun he => hne (ha.inj hx hy he)
  unfold shortOrder
  split_ifs with hxy
  · rfl
  · by_cases hr : rank x < rank y <;> simp [hr] <;> omega

def shortReflectionGuard (holes : ℕ → Bool) (a b d : ℕ) : Bool :=
  holes (a + b * d) || shortAny (b + 1) (fun k => holes (a + 2 * k * d))

def shortReflectionClause (holes : ℕ → Bool) (comparisons : ℕ → ℕ → Bool) (a b d i : ℕ) : Bool :=
  let center := a + b * d
  let point := a + 2 * i * d
  let guard := shortReflectionGuard holes a b d
  (guard || !shortOrder comparisons a center || shortOrder comparisons point center) &&
  (guard || shortOrder comparisons a center || !shortOrder comparisons point center)

def shortReflectionScreen (n : ℕ) (holes : ℕ → Bool) (comparisons : ℕ → ℕ → Bool) : Bool :=
  shortAll ((n + 1) / 2) (fun j =>
    let b := 2 * j + 1
    shortAll ((n - 1) / (2 * b)) (fun t =>
      let d := t + 1
      shortAll (n - 2 * b * d) (fun a =>
        shortAll b (fun i => shortReflectionClause holes comparisons a b d (i + 1)))))

theorem shortReflectionScreen_of_prefix {n : ℕ} {w : ℕ → Option Bool}
    {rank : ℕ → ℕ} (hn : n ≤ 63)
    (ha : Admissible (present (fun i : Fin n => w i.val)) rank) :
    shortReflectionScreen n (fun i => (w i).isNone) (fun x y => decide (rank x < rank y)) = true := by
  have member (i : ℕ) (hi : i < n) (hp : (w i).isNone = false) :
      i ∈ present (fun i : Fin n => w i.val) := by
    refine ⟨hi, ?_⟩
    cases hwi : w i <;> simp_all
  unfold shortReflectionScreen
  apply (shortAll_spec _ _ (by omega)).mpr
  intro j hj
  set b := 2 * j + 1 with hb
  apply (shortAll_spec _ _ (by have := Nat.div_le_self (n - 1) (2 * b); omega)).mpr
  intro t ht
  set d := t + 1 with hd
  have hdpos : 0 < d := by omega
  apply (shortAll_spec _ _ (by omega)).mpr
  intro a haBound
  have hgeom : a + 2 * (b * d) < n := by
    simpa only [Nat.mul_assoc] using (show a + 2 * b * d < n by omega)
  have hbBound : b ≤ 64 := by
    have := Nat.le_mul_of_pos_right b hdpos
    omega
  apply (shortAll_spec _ _ hbBound).mpr
  intro i hi
  have hiBound : i + 1 ≤ b := by omega
  have hodd : Odd b := by rw [hb]; exact ⟨j, by ring⟩
  by_cases hg : shortReflectionGuard (fun k => (w k).isNone) a b d = true
  · simp [shortReflectionClause, hg]
  · have hg' : shortReflectionGuard (fun k => (w k).isNone) a b d = false :=
      Bool.eq_false_of_not_eq_true hg
    have hfalse := Bool.or_eq_false_iff.mp hg'
    have hrowFalse := (shortAny_false _ _).mp hfalse.2
    have hrow : ∀ k, k ≤ b → a + 2 * k * d ∈ present (fun i : Fin n => w i.val) := by
      intro k hk
      apply member _ ?_ (hrowFalse k (by omega))
      have hmul := Nat.mul_le_mul_right d hk
      simpa only [Nat.mul_assoc] using (show a + 2 * (k * d) < n by omega)
    have hc := member (a + b * d) (by omega) hfalse.1
    have hs := sameComparison_reflection ha a b d (i + 1) hodd hdpos hc hrow hiBound
    have hbaseNe : a ≠ a + b * d := by
      have hbpos : 0 < b := by have := Nat.odd_iff.mp hodd; omega
      have := Nat.mul_pos hbpos hdpos
      omega
    have hpointNe : a + 2 * (i + 1) * d ≠ a + b * d := by
      intro he
      have he' : 2 * (i + 1) * d = b * d := Nat.add_left_cancel he
      have he'' : 2 * (i + 1) = b := Nat.eq_of_mul_eq_mul_right hdpos he'
      have := Nat.odd_iff.mp hodd
      omega
    simp only [shortReflectionClause, hg', Bool.false_or]
    rw [shortOrder_rank ha (by simpa using hrow 0 (by omega)) hc hbaseNe,
      shortOrder_rank ha (hrow _ hiBound) hc hpointNe]
    have hsame : decide (rank (a + 2 * (i + 1) * d) < rank (a + b * d)) =
        decide (rank a < rank (a + b * d)) := decide_eq_decide.mpr hs.1
    rw [hsame]
    cases decide (rank a < rank (a + b * d)) <;> rfl


def shortAtMost : List Bool → ℕ → Bool
  | [], _ => true
  | b :: bs, 0 => !b && shortAtMost bs 0
  | b :: bs, k + 1 => shortAtMost bs (k + 1) && (!b || shortAtMost bs k)

theorem shortAtMost_spec (bs : List Bool) (k : ℕ) :
    shortAtMost bs k = true ↔ (bs.map Bool.toNat).sum ≤ k := by
  induction bs generalizing k with
  | nil => simp [shortAtMost]
  | cons b bs ih => cases k <;> cases b <;> simp [shortAtMost, ih]; omega

def shortHoleBudget (n h : ℕ) (holes : ℕ → Bool) : Bool :=
  shortAtMost ((List.range n).map holes) h

theorem shortHoleSum_encode (n : ℕ) (w : ℕ → Option Bool) :
    (((List.range n).map (fun i => (w i).isNone)).map Bool.toNat).sum = indexHoleCount w n := by
  induction n with
  | zero => simp [indexHoleCount]
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero, indexHoleCount, Finset.sum_range_succ] at *
    rw [ih]
    cases w n <;> simp

theorem shortHoleBudget_of_count {n h : ℕ} {w : ℕ → Option Bool} (hc : indexHoleCount w n = h) :
    shortHoleBudget n h (fun i => (w i).isNone) = true := by
  apply (shortAtMost_spec _ _).mpr
  rw [shortHoleSum_encode, hc]

def shortExactly (bs : List Bool) (h : ℕ) : Bool :=
  shortAtMost bs h && if h = 0 then true else !shortAtMost bs (h - 1)

theorem shortExactly_spec (bs : List Bool) (h : ℕ) :
    shortExactly bs h = true ↔ (bs.map Bool.toNat).sum = h := by
  cases h <;> simp [shortExactly, shortAtMost_spec, Bool.eq_false_iff] <;> omega

theorem shortExactly_of_count {n h : ℕ} {w : ℕ → Option Bool} (hc : indexHoleCount w n = h) :
    shortExactly ((List.range n).map (fun i => (w i).isNone)) h = true := by
  apply (shortExactly_spec _ _).mpr
  rw [shortHoleSum_encode, hc]

def shortRefinedBound (kind : ScoreKind) (n h q upper : ℕ) : Prop :=
  ∀ holes marks : ℕ → Bool, ∀ comparisons : ℕ → ℕ → Bool,
    (shortCmp (shortHoleBits n holes) (shortNumber (shortWidth n) h)).2 = true →
    (shortRawScreen n holes marks comparisons && shortReflectionScreen n holes comparisons &&
      shortHoleBudget n h holes) = true →
    shortLe (shortScoreBits kind n q holes marks) (shortNumber (shortScoreWidth kind n) upper) = true

theorem shortRefinedBound_sound {kind : ScoreKind} {n h q upper : ℕ}
    (hc : shortRefinedBound kind n h q upper) (hn : n ≤ 63) :
    BoundForRows kind q n h upper := by
  intro w hw hholes
  obtain ⟨rank, cut, ha, hp⟩ := hw
  have hh : (shortCmp (shortHoleBits n (fun i => (w i).isNone)) (shortNumber (shortWidth n) h)).2 = true := by
    apply (shortCmp_spec _ _ (by rw [shortHoleBits_spec, shortNumber_length])).2.mpr
    rw [shortHoleBits_encode, hholes, shortNumber_value]
  have hb := hc (fun i => (w i).isNone) (fun i => (w i).getD false)
    (fun x y => decide (rank x < rank y)) hh
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨shortRawScreen_of_prefix hn ha hp, shortReflectionScreen_of_prefix hn ha⟩,
      shortHoleBudget_of_count hholes⟩)
  exact shortScoreBits_bound hn hb

def shortPrefixScreen (n : ℕ) (holes marks : ℕ → Bool) (comparisons : ℕ → ℕ → Bool) : Bool :=
  shortAll n (fun y => shortAll y (fun x =>
    (holes x || holes y || !marks x || marks y || comparisons x y) &&
    (holes x || holes y || marks x || !marks y || !comparisons x y)))

theorem shortPrefixScreen_of_prefix {n : ℕ} {w : ℕ → Option Bool}
    {rank : ℕ → ℕ} {cut : ℕ} (hn : n ≤ 63)
    (ha : Admissible (present (fun i : Fin n => w i.val)) rank)
    (hp : IsPrefix (fun i : Fin n => w i.val) rank cut) :
    shortPrefixScreen n (fun i => (w i).isNone) (fun i => (w i).getD false)
      (fun x y => decide (rank x < rank y)) = true := by
  have hs := shortRawScreen_of_prefix hn ha hp
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).1).1

def shortComponentBound (kind : ScoreKind) (n h q upper : ℕ) : Prop :=
  ∀ holes marks : ℕ → Bool, ∀ comparisons : ℕ → ℕ → Bool,
    shortExactly ((List.range n).map holes) h = true →
    (shortPrefixScreen n holes marks comparisons && shortReflectionScreen n holes comparisons) = true →
    shortLe (shortScoreBits kind n q holes marks) (shortNumber (shortScoreWidth kind n) upper) = true

theorem shortComponentBound_sound {kind : ScoreKind} {n h q upper : ℕ}
    (hc : shortComponentBound kind n h q upper) (hn : n ≤ 63) :
    BoundForRows kind q n h upper := by
  intro w hw hholes
  obtain ⟨rank, cut, ha, hp⟩ := hw
  have hh := shortExactly_of_count hholes
  have hb := hc (fun i => (w i).isNone) (fun i => (w i).getD false)
    (fun x y => decide (rank x < rank y)) hh
    (Bool.and_eq_true_iff.mpr ⟨shortPrefixScreen_of_prefix hn ha hp, shortReflectionScreen_of_prefix hn ha⟩)
  exact shortScoreBits_bound hn hb

end Erdos197Density.Rows

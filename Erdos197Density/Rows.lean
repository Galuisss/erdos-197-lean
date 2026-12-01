import Erdos197Density.Basic

/-! Finite rows, fair filling of holes, and kernel-checked row bounds. -/

namespace Erdos197Density.Rows

open scoped BigOperators

/-- `none` is a hole; present entries carry their prefix mark. -/
abbrev Row (n : ℕ) := Fin n → Option Bool

def present {n : ℕ} (w : Row n) : Set ℕ :=
  {i | ∃ hi : i < n, (w ⟨i, hi⟩).isSome = true}

def IsPrefix {n : ℕ} (w : Row n) (rank : ℕ → ℕ) (cut : ℕ) : Prop :=
  ∀ (i : Fin n) (b : Bool), w i = some b → (b = true ↔ rank i < cut)

/-- The four-term obstruction used by the finite row filter. -/
def FourAPScreen {n : ℕ} (w : Row n) : Prop :=
  ∀ a b c d : Fin n, a < b → a.val + c.val = 2 * b.val →
    b.val + d.val = 2 * c.val →
    ¬ ((w a = some false ∧ w b = some true ∧ w c = some true ∧ w d = some false) ∨
       (w a = some true ∧ w b = some false ∧ w c = some false ∧ w d = some true))

instance {n : ℕ} (w : Row n) : Decidable (FourAPScreen w) :=
  by unfold FourAPScreen; infer_instance

theorem fourAPScreen_of_prefix {n : ℕ} {w : Row n} {rank : ℕ → ℕ} {cut : ℕ}
    (ha : Admissible (present w) rank) (hp : IsPrefix w rank cut) : FourAPScreen w := by
  intro a b c d hab habc hbcd hbad
  have member (i : Fin n) (v : Bool) (hi : w i = some v) : i.val ∈ present w :=
    ⟨i.isLt, by simp [hi]⟩
  rcases hbad with ⟨h₀, h₁, h₂, h₃⟩ | ⟨h₀, h₁, h₂, h₃⟩
  · have m₁ := ha.mid a b c (member a false h₀) (member b true h₁)
      (member c true h₂) hab habc
    have m₂ := ha.mid b c d (member b true h₁) (member c true h₂)
      (member d false h₃) (by omega) hbcd
    have p₀ := hp a false h₀
    have p₁ := hp b true h₁
    have p₂ := hp c true h₂
    have p₃ := hp d false h₃
    simp at p₀ p₁ p₂ p₃
    omega
  · have m₁ := ha.mid a b c (member a true h₀) (member b false h₁)
      (member c false h₂) hab habc
    have m₂ := ha.mid b c d (member b false h₁) (member c false h₂)
      (member d true h₃) (by omega) hbcd
    have p₀ := hp a true h₀
    have p₁ := hp b false h₁
    have p₂ := hp c false h₂
    have p₃ := hp d true h₃
    simp at p₀ p₁ p₂ p₃
    have hne : rank b ≠ rank c := by
      intro he
      have := ha.inj (member b false h₁) (member c false h₂) he
      omega
    omega

def fill {n : ℕ} (w : Row n) (f : Fin n → Bool) (i : Fin n) : Bool :=
  (w i).getD (f i)

/-- Twice the expected disagreement of a pair under independent fair hole marks. -/
def pairScore (a b : Option Bool) : ℕ :=
  match a, b with
  | some x, some y => if x = y then 0 else 2
  | _, _ => 1

def pairs (n q : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1.val + q = p.2.val)

def score {n : ℕ} (w : Row n) (q : ℕ) : ℕ :=
  ∑ p ∈ pairs n q, pairScore (w p.1) (w p.2)

def disagreements {n : ℕ} (f : Fin n → Bool) (q : ℕ) : ℕ :=
  ∑ p ∈ pairs n q, if f p.1 = f p.2 then 0 else 1

/-- Four times the expected coupled count `D_q + 2 D_(2q)`. -/
def jointScore {n : ℕ} (w : Row n) (q : ℕ) : ℕ :=
  2 * score w q + 4 * score w (2 * q)

def holeCount {n : ℕ} (w : Row n) : ℕ :=
  (Finset.univ.filter (fun i => w i = none)).card

noncomputable def ofRank (S : Set ℕ) (rank : ℕ → ℕ) (cut base step n : ℕ) : Row n := by
  classical
  exact fun i => if base + step * i.val ∈ S then
    some (decide (rank (base + step * i.val) < cut)) else none

theorem mem_present_ofRank (S : Set ℕ) (rank : ℕ → ℕ) (cut base step n i : ℕ) :
    i ∈ present (ofRank S rank cut base step n) ↔ i < n ∧ base + step * i ∈ S := by
  classical
  simp only [present, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hi, hm⟩
    refine ⟨hi, ?_⟩
    simpa [ofRank] using hm
  · rintro ⟨hi, hm⟩
    exact ⟨hi, by simp [ofRank, hm]⟩

theorem ofRank_admissible {S : Set ℕ} {rank : ℕ → ℕ} (ha : Admissible S rank)
    (cut base step n : ℕ) (hstep : 0 < step) :
    Admissible (present (ofRank S rank cut base step n))
      (fun i => rank (base + step * i)) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy he
    have hx' := (mem_present_ofRank S rank cut base step n x).mp hx
    have hy' := (mem_present_ofRank S rank cut base step n y).mp hy
    have he' := ha.inj hx'.2 hy'.2 he
    exact Nat.eq_of_mul_eq_mul_left hstep (Nat.add_left_cancel he')
  · intro x y z hx hy hz hxy he
    apply ha.mid _ _ _
      ((mem_present_ofRank S rank cut base step n x).mp hx).2
      ((mem_present_ofRank S rank cut base step n y).mp hy).2
      ((mem_present_ofRank S rank cut base step n z).mp hz).2
    · exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hxy hstep) base
    · calc
        (base + step * x) + (base + step * z) = 2 * base + step * (x + z) := by ring
        _ = 2 * (base + step * y) := by rw [he]; ring

theorem ofRank_isPrefix (S : Set ℕ) (rank : ℕ → ℕ) (cut base step n : ℕ) :
    IsPrefix (ofRank S rank cut base step n) (fun i => rank (base + step * i)) cut := by
  classical
  intro i b hb
  simp only [ofRank] at hb
  split_ifs at hb with hmem
  cases b <;> simp_all

theorem ofRank_screen {S : Set ℕ} {rank : ℕ → ℕ} (ha : Admissible S rank)
    (cut base step n : ℕ) (hstep : 0 < step) :
    FourAPScreen (ofRank S rank cut base step n) :=
  fourAPScreen_of_prefix (ofRank_admissible ha cut base step n hstep)
    (ofRank_isPrefix S rank cut base step n)

private def flipAt {n : ℕ} (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  Function.Involutive.toPerm (fun f => Function.update f i (!(f i))) (by
    intro f
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h])

private theorem flipAt_eq {n : ℕ} (i : Fin n) (f : Fin n → Bool) :
    flipAt i f = Function.update f i (!(f i)) := rfl

private theorem flip_pair {n : ℕ} (w : Row n) (i j : Fin n) (hij : i ≠ j)
    (hi : w i = none) (f : Fin n → Bool) :
    (if fill w f i = fill w f j then (0 : ℚ) else 1) +
      (if fill w (flipAt i f) i = fill w (flipAt i f) j then (0 : ℚ) else 1) = 1 := by
  simp only [fill, hi, Option.getD_none, flipAt_eq,
    Function.update_self, Function.update_of_ne hij.symm]
  cases hfi : f i <;> cases hfj : (w j).getD (f j) <;> simp

theorem expected_pair_of_hole {n : ℕ} (w : Row n) (i j : Fin n) (hij : i ≠ j)
    (hi : w i = none) :
    (𝔼 f : Fin n → Bool, if fill w f i = fill w f j then (0 : ℚ) else 1) = 1 / 2 := by
  let D : (Fin n → Bool) → ℚ := fun f => if fill w f i = fill w f j then 0 else 1
  have he : (𝔼 f, D (flipAt i f)) = 𝔼 f, D f := by
    apply Finset.expect_equiv (flipAt i)
    · simp
    · intro f _
      rfl
  have hs : (𝔼 f, (D f + D (flipAt i f))) = 1 := by
    calc
      _ = 𝔼 _f : Fin n → Bool, (1 : ℚ) := by
        apply Finset.expect_congr rfl
        intro f _
        exact flip_pair w i j hij hi f
      _ = 1 := Fintype.expect_const _
  rw [Finset.expect_add_distrib, he] at hs
  change (𝔼 f, D f) = 1 / 2
  linarith

theorem expected_pair {n : ℕ} (w : Row n) (i j : Fin n) (hij : i ≠ j) :
    (pairScore (w i) (w j) : ℚ) =
      2 * (𝔼 f : Fin n → Bool, if fill w f i = fill w f j then (0 : ℚ) else 1) := by
  cases hi : w i with
  | none => simp [pairScore, expected_pair_of_hole w i j hij hi]
  | some a =>
    cases hj : w j with
    | none =>
      have he := expected_pair_of_hole w j i hij.symm hj
      have hc : (𝔼 f : Fin n → Bool,
          if fill w f i = fill w f j then (0 : ℚ) else 1) =
          (𝔼 f : Fin n → Bool, if fill w f j = fill w f i then (0 : ℚ) else 1) := by
        apply Finset.expect_congr rfl
        intro f _
        simp only [eq_comm]
      simp [pairScore, hc, he]
    | some b => simp [pairScore, fill, hi, hj]

theorem score_eq_twice_expectation {n : ℕ} (w : Row n) (q : ℕ) (hq : 0 < q) :
    (score w q : ℚ) = 2 * (𝔼 f : Fin n → Bool, (disagreements (fill w f) q : ℚ)) := by
  simp only [score, disagreements, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
  rw [Finset.expect_sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  apply expected_pair
  have hp' := (Finset.mem_filter.mp hp).2
  intro he
  have := congrArg Fin.val he
  omega

theorem jointScore_eq_four_expectation {n : ℕ} (w : Row n) (q : ℕ) (hq : 0 < q) :
    (jointScore w q : ℚ) = 4 * (𝔼 f : Fin n → Bool,
      ((disagreements (fill w f) q : ℚ) + 2 * disagreements (fill w f) (2 * q))) := by
  simp only [jointScore, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [score_eq_twice_expectation w q hq, score_eq_twice_expectation w (2 * q) (by omega)]
  rw [Finset.expect_add_distrib, ← Finset.mul_expect]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem four_row_bound : ∀ w : Row 4, FourAPScreen w → jointScore w 1 ≤ 20 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem four_row_hole_price :
    ∀ w : Row 4, FourAPScreen w → jointScore w 1 + 2 * holeCount w ≤ 22 := by
  decide

theorem four_row_expected_bound (w : Row 4) (hw : FourAPScreen w) :
    (𝔼 f : Fin 4 → Bool,
      ((disagreements (fill w f) 1 : ℚ) + 2 * disagreements (fill w f) 2)) ≤ 5 := by
  have hs : (jointScore w 1 : ℚ) ≤ 20 := by exact_mod_cast four_row_bound w hw
  rw [jointScore_eq_four_expectation w 1 (by decide)] at hs
  norm_num at hs ⊢
  linarith

/-- A genuine prefix on any four-term arithmetic row obeys the checked joint price. -/
theorem actual_four_row_expected_bound {S : Set ℕ} {rank : ℕ → ℕ}
    (ha : Admissible S rank) (cut base step : ℕ) (hstep : 0 < step) :
    let w := ofRank S rank cut base step 4
    (𝔼 f : Fin 4 → Bool,
      ((disagreements (fill w f) 1 : ℚ) + 2 * disagreements (fill w f) 2)) ≤ 5 := by
  exact four_row_expected_bound _ (ofRank_screen ha cut base step 4 hstep)

end Erdos197Density.Rows

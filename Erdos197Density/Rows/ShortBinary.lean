import Erdos197Density.Rows.ShortSat

/-! Boolean binary arithmetic for short-row SAT bounds. -/

namespace Erdos197Density.Rows

open scoped BigOperators

def shortValue : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * shortValue bs

def shortCarry (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

def shortAdd : List Bool → List Bool → Bool → List Bool × Bool
  | [], _, c => ([], c)
  | a :: as, b :: bs, c =>
    ((a ^^ b ^^ c) :: (shortAdd as bs (shortCarry a b c)).1,
      (shortAdd as bs (shortCarry a b c)).2)
  | _ :: _, [], c => ([], c)

theorem shortValue_lt (bs : List Bool) : shortValue bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [shortValue]
  | cons b bs ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [shortValue, List.length_cons, pow_succ]
    omega

theorem shortAdd_spec (as bs : List Bool) (hlen : as.length = bs.length) (c : Bool) :
    (shortAdd as bs c).1.length = as.length ∧
    shortValue (shortAdd as bs c).1 + 2 ^ as.length * (shortAdd as bs c).2.toNat =
      shortValue as + shortValue bs + c.toNat := by
  induction as generalizing bs c with
  | nil =>
    have he : bs = [] := by simpa using hlen.symm
    subst bs
    simp [shortAdd, shortValue]
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      have ht := ih bs hlen' (shortCarry a b c)
      have hhead : (a ^^ b ^^ c).toNat + 2 * (shortCarry a b c).toNat =
          a.toNat + b.toNat + c.toNat := by
        cases a <;> cases b <;> cases c <;> decide
      simp only [shortAdd] at ht ⊢
      constructor
      · simp [ht.1]
      · simp only [shortValue, List.length_cons, pow_succ]
        nlinarith [ht.2]

theorem shortAdd_value (as bs : List Bool) (hlen : as.length = bs.length) :
    shortValue (shortAdd as bs false).1 = (shortValue as + shortValue bs) % 2 ^ as.length := by
  have hs := (shortAdd_spec as bs hlen false).2
  simp only [Bool.toNat_false, Nat.add_zero] at hs
  have hout : shortValue (shortAdd as bs false).1 < 2 ^ as.length := by
    rw [← (shortAdd_spec as bs hlen false).1]
    exact shortValue_lt _
  have hm := congrArg (fun value => value % 2 ^ as.length) hs
  simpa only [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod,
    Nat.mod_eq_of_lt hout] using hm

def shortNumber : ℕ → ℕ → List Bool
  | 0, _ => []
  | width + 1, value => value.testBit 0 :: shortNumber width (value / 2)

theorem shortNumber_length (width value : ℕ) : (shortNumber width value).length = width := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih => simp [shortNumber, ih]

theorem shortValue_append (as bs : List Bool) :
    shortValue (as ++ bs) = shortValue as + 2 ^ as.length * shortValue bs := by
  induction as with
  | nil => simp [shortValue]
  | cons a as ih => simp only [List.cons_append, shortValue, ih, List.length_cons, pow_succ]; ring

theorem shortValue_replicate_false (n : ℕ) : shortValue (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, shortValue, ih]

theorem shortNumber_value (width value : ℕ) :
    shortValue (shortNumber width value) = value % 2 ^ width := by
  have bit (v : ℕ) : (v.testBit 0).toNat = v % 2 := by
    have hm := Nat.mod_lt v (by omega : 0 < 2)
    rw [Nat.testBit_zero]
    by_cases h : v % 2 = 1 <;> simp [h]; omega
  induction width generalizing value with
  | zero => change 0 = value % 1; omega
  | succ width ih =>
    simp only [shortNumber, shortValue, bit, ih]
    have he := Nat.mod_add_div (value % (2 * 2 ^ width)) 2
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at he
    simpa only [pow_succ, Nat.mul_comm] using he

def shortBinarySum (width : ℕ) : List (List Bool) → List Bool
  | [] => shortNumber width 0
  | bs :: bss => (shortAdd bs (shortBinarySum width bss) false).1

theorem shortBinarySum_spec (width : ℕ) (values : List (List Bool)) (hlen : ∀ bs ∈ values, bs.length = width) :
    (shortBinarySum width values).length = width ∧
    shortValue (shortBinarySum width values) = (values.map shortValue).sum % 2 ^ width := by
  induction values with
  | nil => simp [shortBinarySum, shortNumber_length, shortNumber_value]
  | cons bs bss ih =>
    have hb := hlen bs (by simp)
    have ht := ih (fun xs hxs => hlen xs (by simp [hxs]))
    constructor
    · exact ((shortAdd_spec bs (shortBinarySum width bss) (by omega) false).1).trans hb
    · rw [shortBinarySum, shortAdd_value _ _ (by omega), hb, ht.2]
      simp only [List.map_cons, List.sum_cons, Nat.add_mod_mod]

def shortCmp : List Bool → List Bool → Bool × Bool
  | [], [] => (false, true)
  | a :: as, b :: bs =>
    ((shortCmp as bs).1 || ((shortCmp as bs).2 && !a && b),
      (shortCmp as bs).2 && (a == b))
  | _, _ => (false, false)

theorem shortCmp_spec (as bs : List Bool) (hlen : as.length = bs.length) :
    ((shortCmp as bs).1 = true ↔ shortValue as < shortValue bs) ∧
    ((shortCmp as bs).2 = true ↔ shortValue as = shortValue bs) := by
  induction as generalizing bs with
  | nil =>
    have he : bs = [] := by simpa using hlen.symm
    subst bs
    simp [shortCmp, shortValue]
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have ht := ih bs (by simpa using hlen)
      rcases hc : shortCmp as bs with ⟨lt, eq⟩
      simp only [hc] at ht
      cases a <;> cases b <;> cases lt <;> cases eq <;>
        simp_all [shortCmp, shortValue] <;> omega

def shortLe (as bs : List Bool) : Bool := (shortCmp as bs).1 || (shortCmp as bs).2

theorem shortLe_spec (as bs : List Bool) (hlen : as.length = bs.length) :
    shortLe as bs = true ↔ shortValue as ≤ shortValue bs := by
  simp only [shortLe, Bool.or_eq_true, (shortCmp_spec as bs hlen).1, (shortCmp_spec as bs hlen).2]
  omega

end Erdos197Density.Rows

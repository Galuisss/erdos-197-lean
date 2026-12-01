import Erdos197Density.Rows.ShortCoverWalk.Words
import Erdos197Density.Rows.ShortCoverWalk.Columns

namespace Walk.Word
open Erdos197Density.Rows.ShortCover.WalkTable

def value (i : ℕ) : Word → ℕ
  | [] => 0
  | b::xs => (b.testBit i).toNat + 2*value i xs

private theorem readBits_low (f : ℕ → Bool) (bits : ℕ) :
    readBits f (bits+1) = (f 0).toNat + 2*readBits (fun j => f (j+1)) bits := by
  apply Nat.eq_of_testBit_eq
  intro j
  have flip : (f 0).toNat < 2^1 := by cases f 0 <;> decide
  rw [Nat.add_comm (f 0).toNat, show (2:ℕ) = 2^1 by decide, Nat.testBit_two_pow_mul_add _ flip]
  cases j with
  | zero => rw [readBits_bit]; cases h : f 0 <;> rfl
  | succ j => simp [readBits_bit]

theorem value_read (x w off width fieldNo bits i : ℕ) (hi : i<width) :
    value i (read x w off width fieldNo bits) = field x w (off+i) fieldNo bits := by
  induction bits generalizing fieldNo with
  | zero => rfl
  | succ k ih =>
    rw [read,value,ih]
    unfold field
    rw [readBits_low]
    congr 1
    · simp [Nat.testBit_shiftRight,hi,Nat.add_assoc]
    · congr 2
      funext a
      rw [show fieldNo+1+a = fieldNo+(a+1) by omega]

private theorem value_append (i : ℕ) (xs ys : Word) :
    value i (xs++ys) = value i xs + 2^xs.length * value i ys := by
  induction xs with
  | nil => simp [value]
  | cons a as ih => simp only [List.cons_append,value,List.length_cons,ih,pow_succ]; ring

theorem value_constant (ones v bits i : ℕ) (ho : ones.testBit i = true) :
    value i (constant ones v bits) = v % 2^bits := by
  induction bits with
  | zero => simp [constant,value,Nat.mod_one]
  | succ k ih =>
    rw [constant,List.range_succ,List.map_append,value_append]
    change value i (constant ones v k) + _ = _
    rw [ih]
    simp only [List.length_map,List.length_range,List.map_cons,List.map_nil,value,Nat.mul_zero,Nat.add_zero]
    rw [Nat.mod_pow_succ (x := v) (b := 2) (k := k)]
    by_cases h : v.testBit k = true
    · have rem := (of_decide_eq_true ((Nat.testBit_eq_decide_div_mod_eq (x := v) (i := k)) ▸ h))
      simp [h,ho,rem]
    · have zero : v / 2^k % 2 = 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq] at h
        simp only [decide_eq_true_eq] at h
        omega
      simp [h,zero]

theorem value_mask (i b : ℕ) (x : Word) :
    value i (mask b x) = if b.testBit i then value i x else 0 := by
  induction x with
  | nil => simp [mask,value]
  | cons a xs ih =>
    change ((a &&& b).testBit i).toNat + 2*value i (mask b xs) = _
    rw [ih,Nat.testBit_and]
    cases b.testBit i <;> simp [value]

private theorem value_carry (i : ℕ) (ys : Word) (c : ℕ) :
    value i (addCarry ys c) = value i ys + (c.testBit i).toNat := by
  induction ys generalizing c with
  | nil => simp [value,addCarry]
  | cons y ys ih =>
    simp only [addCarry,value,ih,Nat.testBit_xor,Nat.testBit_and]
    cases y.testBit i <;> cases c.testBit i <;> simp <;> omega

theorem value_add (i : ℕ) (xs ys : Word) (c : ℕ) :
    value i (add xs ys c) = value i xs + value i ys + (c.testBit i).toNat := by
  induction xs, ys, c using add.induct with
  | case1 => simp [add,value,value_carry]
  | case2 x xs c ih =>
    rw [add]
    simp only [value,ih]
    simp only [value,Nat.testBit_and,Nat.testBit_xor]
    cases hx : x.testBit i <;> cases hc : c.testBit i <;> simp [hx,hc] <;> omega
  | case3 x xs y ys c z ih =>
    dsimp only [z] at ih
    rw [add]
    simp only [value,ih]
    simp only [value,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or]
    cases hx : x.testBit i <;> cases hy : y.testBit i <;> cases hc : c.testBit i <;> simp [hx,hy,hc] <;> omega

theorem value_mul (i : ℕ) (xs ys : Word) :
    value i (mul xs ys) = value i xs * value i ys := by
  induction ys with
  | nil => simp [mul,value]
  | cons a ys ih =>
    rw [mul,value_add,value_mask,value,ih,value]
    cases a.testBit i <;> simp <;> ring

private theorem anyBit_true (ys : Word) (i : ℕ) :
    (anyBit ys).testBit i = true ↔ value i ys ≠ 0 := by
  induction ys with
  | nil => simp [anyBit,value]
  | cons y ys ih =>
    simp only [anyBit,Nat.testBit_or,Bool.or_eq_true,ih,value]
    cases y.testBit i <;> simp <;> omega

theorem mismatch_bit (xs ys : Word) (i : ℕ) :
    (mismatch xs ys).testBit i = decide (value i xs ≠ value i ys) := by
  induction xs, ys using mismatch.induct with
  | case1 ys =>
    apply Bool.eq_iff_iff.mpr
    change (anyBit ys).testBit i = true ↔ decide (0 ≠ value i ys) = true
    rw [anyBit_true,decide_eq_true_eq]
    exact ne_comm
  | case2 x xs ih =>
    rw [mismatch,Nat.testBit_or,ih]
    simp only [value]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    by_cases hx : x.testBit i = true <;> by_cases hz : value i xs = 0 <;> simp [hx,hz] <;> omega
  | case3 x xs y ys ih =>
    rw [mismatch,Nat.testBit_or,ih,Nat.testBit_xor]
    simp only [value]
    by_cases hx : x.testBit i = true <;> by_cases hy : y.testBit i = true <;> simp [hx,hy] <;> omega

theorem le_bit (ones i : ℕ) (ho : ones.testBit i = true) (xs ys : Word) (carry : ℕ) :
    (le ones xs ys carry).testBit i =
      decide (value i xs + (!carry.testBit i).toNat ≤ value i ys) := by
  induction xs, ys, carry using le.induct ones with
  | case1 ys c =>
    apply Bool.eq_iff_iff.mpr
    simp only [le,Nat.testBit_or,Bool.or_eq_true,anyBit_true,value,decide_eq_true_eq]
    cases c.testBit i <;> simp <;> omega
  | case2 x xs c ih =>
    rw [le,ih]
    simp only [value,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,ho]
    by_cases hx : x.testBit i = true <;> by_cases hc : c.testBit i = true <;> simp [hx,hc] <;> omega
  | case3 x xs y ys c ih =>
    rw [le,ih]
    simp only [value,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,ho]
    by_cases hx : x.testBit i = true <;> by_cases hy : y.testBit i = true <;> by_cases hc : c.testBit i = true <;> simp [hx,hy,hc] <;> omega

end Walk.Word

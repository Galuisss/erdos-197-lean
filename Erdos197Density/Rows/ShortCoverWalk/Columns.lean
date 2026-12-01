import Erdos197Density.Rows.ShortCoverWalk.Routing
import Erdos197Density.Rows.ShortCover

namespace Erdos197Density.Rows.ShortCover.WalkTable

theorem readBits_lt (f : ℕ → Bool) (k : ℕ) : readBits f k < 2^k := by
  induction k with
  | zero => simp [readBits]
  | succ k ih =>
    apply Nat.or_lt_two_pow
    · split <;> simp [pow_succ, Nat.two_pow_pos]
    · rw [pow_succ]; omega

theorem readBits_bit (f : ℕ → Bool) (k j : ℕ) :
    (readBits f k).testBit j = (decide (j < k) && f j) := by
  induction k with
  | zero => simp [readBits]
  | succ k ih =>
    simp only [readBits,Nat.testBit_or,ih]
    by_cases he : j=k
    · subst j; cases h : f k <;> simp [h,Nat.testBit_two_pow]
    · have hiff : j < k+1 ↔ j < k := by omega
      cases h : f k <;> simp [h,Nat.testBit_two_pow,Ne.symm he,hiff]


def cube (x w k len row : ℕ) : Cube :=
  ⟨field x w row k len, field x w row (k+len) len⟩

theorem col_bit (x w bits k off i : ℕ) :
    (Leaves.col x w bits k off).testBit i =
      (decide (i < bits) && x.testBit (w*k+off+i)) := by
  simp [Leaves.col,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,Bool.and_comm]

theorem slice_bit (x w start len i : ℕ) :
    (Leaves.slice x w start len).testBit i =
      (decide (i < w*len) && x.testBit (w*start+i)) := by
  simp [Leaves.slice,Nat.testBit_shiftRight]

theorem mask_bit (n off i : ℕ) :
    (((2^n-1) <<< off).testBit i = true) ↔ off ≤ i ∧ i < off+n := by
  simp only [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true_iff,
    decide_eq_true_eq]
  omega

theorem word_lt (x k : ℕ) (h : ∀ i, k ≤ i → x.testBit i = false) : x < 2^k := by
  have eq : x % 2^k = x := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · simp [Nat.testBit_mod_two_pow,hi]
    · simp [Nat.testBit_mod_two_pow,hi,h i (by omega)]
  exact eq ▸ Nat.mod_lt x (Nat.two_pow_pos k)

theorem route_lt (w : ℕ) (st : List Wire.Stage) (hs : st.all (fun s => s.ok w) = true)
    (x : ℕ) (hx : x < 2^w) : Wire.route st x < 2^w := by
  induction st generalizing x with
  | nil => exact hx
  | cons s tail ih =>
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp hs
    apply ih rest
    apply word_lt
    intro i hi
    have sb : s.m <<< s.d < 2^w := of_decide_eq_true (Bool.and_eq_true_iff.mp head).2
    have off {z : ℕ} (hz : z < 2^w) : z.testBit i = false :=
      Nat.testBit_lt_two_pow (hz.trans_le (Nat.pow_le_pow_right (by decide) hi))
    rw [s.bit_apply head]
    simp [Wire.Stage.index,off sb,off ((Nat.le_shiftLeft ..).trans_lt sb),off hx]

/-- Every read has one common source across all the fields of the packed record. -/
theorem lookup {w lg writes reads ctrl x i : ℕ}
    (hc : Compact.joinedTable w lg writes reads ctrl x = true)
    (hi : writes ≤ i) (hr : i < writes+reads) :
    ∃ j < w, (j < writes ∨ writes+reads ≤ j) ∧
      ∀ k < 2^lg, x.testBit (w*k+i) = x.testBit (w*k+j) := by
  simp only [Compact.joinedTable, Bool.and_eq_true_iff, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨hw,hs⟩,hz⟩,ha⟩ := hc
  let flags := (2^reads-1) <<< writes
  have bounded : flags < 2^w := by
    apply word_lt
    intro a h
    exact Bool.eq_false_of_not_eq_true (fun hbit => by
      have := (mask_bit reads writes a).mp hbit; omega)
  obtain ⟨j,hj,hbits⟩ := Packed.exactLookup hs rfl (route_lt _ _ hs flags bounded)
    hz ha ⟨i,by omega⟩ ((mask_bit reads writes i).mpr ⟨hi,by omega⟩)
  refine ⟨j, j.isLt, ?_, hbits⟩
  by_contra! h
  have bad := (mask_bit reads writes j).mpr (show writes ≤ j.val ∧ j.val < writes+reads by omega)
  change flags.testBit j = false at hj
  simp [flags,bad] at hj

end Erdos197Density.Rows.ShortCover.WalkTable

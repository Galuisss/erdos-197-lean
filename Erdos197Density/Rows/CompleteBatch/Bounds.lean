import Erdos197Density.Rows.CompleteBatch.Coverage
import Erdos197Density.Rows.ShortCoverWalk.Scores
import Erdos197Density.Rows.Bounds

namespace Erdos197Density.Rows.CompleteBatch
open ShortCover.WalkTable

private theorem equal_count {t : Table} {n w i : ℕ} (hi : i<t.size)
    (bits : ∀ p<n, (t.col p).testBit i = w.testBit p) (q : ℕ) :
    amount i (equalCols t n q) + wordDisagreements n q w = n-q := by
  have upto (k) (limit : k≤n-q) :
      amount i ((List.range k).map fun p => t.mask ^^^ (t.col p ^^^ t.col (p+q))) +
        (∑ p ∈ Finset.range k, if w.testBit p = w.testBit (p+q) then 0 else 1) = k := by
    have sumCols (l : List Nat) (f : Nat → ℕ) :
        amount i (l.map f) = (l.map (fun p => ((f p).testBit i).toNat)).sum := by
      induction l with
      | nil => rfl
      | cons a as ih => simp [amount,ih]
    rw [sumCols]
    induction k with
    | zero => simp
    | succ k ih =>
      have prior := ih (by omega)
      rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.testBit_xor,
        mask_bit,hi,decide_true,bits k (by omega),bits (k+q) (by omega)]
      simp only [Nat.testBit_xor,mask_bit,hi,decide_true,Bool.true_xor] at prior
      cases w.testBit k <;> cases w.testBit (k+q) <;> simp at * <;> omega
  exact upto (n-q) le_rfl

theorem word_bound {t : Table} {n word q u : ℕ} (joint : Bool)
    (entry : Contains t n word) (h : scoreOK t n joint q u = true) :
    integerWordScore (if joint then .joint else .single) n q word ≤ u := by
  obtain ⟨i,hi,bits⟩ := entry
  have mask : t.mask.testBit i = true := by simp [mask_bit,hi]
  have first := equal_count hi bits q
  have second := equal_count hi bits (2*q)
  cases joint <;> simp only [scoreOK,Bool.false_eq_true,ite_false,ite_true,Bool.and_eq_true_iff,
    decide_eq_true_eq] at h ⊢
  all_goals
    obtain ⟨small,check⟩ := h
    have z := congrArg (fun v : ℕ => v.testBit i) (eq_of_beq check)
    simp only [Nat.testBit_and,mask,Bool.true_and] at z
    have count := scoreDigits_sound i 10 _ _ _ _ small z
    simp only [mask,Bool.not_true,Bool.toNat_false,Nat.add_zero,amount,Nat.mul_zero] at count
    simp only [integerWordScore]
    omega

theorem bound {n q u : ℕ} {goals : List (Bool × ℕ × ℕ)} {joint : Bool}
    (cert : Certified n goals) (mem : (joint,q,u) ∈ goals) :
    BoundForRows (if joint then .joint else .single) q n 0 u := by
  obtain ⟨t,reach,checks⟩ := cert
  intro w hw holes
  rw [indexIntegerScore_of_no_holes _ _ _ _ holes]
  let word := encodeWord (fun i : Fin n => (w i.val).getD false)
  have real : RealizableWord n word := hw.no_holes_word holes
  have accepted : Contains t n word := reachable_sound reach real
  have h : scoreOK t n joint q u = true := List.all_eq_true.mp checks (joint,q,u) mem
  exact word_bound joint accepted h

end Erdos197Density.Rows.CompleteBatch

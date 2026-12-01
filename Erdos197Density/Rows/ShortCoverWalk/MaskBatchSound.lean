import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverWalk.Verified
import Erdos197Density.Rows.ShortCoverMirror

namespace Erdos197Density.Rows.ShortCover.WalkTable
open Walk

private def reverseBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, m => 2^n * (m.testBit 0).toNat + reverseBits n (m/2)

private theorem reverse_lt (n m : ℕ) : reverseBits n m < 2^n := by
  induction n generalizing m with
  | zero => simp [reverseBits]
  | succ n ih =>
    have := ih (m/2)
    rw [reverseBits,pow_succ]
    cases m.testBit 0 <;> simp <;> omega

private theorem reverse_zero (n : ℕ) : reverseBits n 0 = 0 := by
  induction n <;> simp [reverseBits, *]

private theorem reverse_bit {i n : ℕ} (hi : i<n) (m : ℕ) :
    (reverseBits n m).testBit i = m.testBit (n-1-i) := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    rw [reverseBits,Nat.testBit_two_pow_mul_add _ (reverse_lt n (m/2))]
    by_cases h : i<n
    · rw [if_pos h,ih h,Nat.testBit_div_two]
      congr 1; omega
    · have e : i=n := by omega
      subst i
      simp only [Nat.lt_irrefl,ite_false,Nat.sub_self,Nat.add_sub_cancel]
      cases h : m.testBit 0 <;> rfl

private theorem zeros (n : ℕ) : holeMasks n 0 = [0] := by
  induction n <;> simp [holeMasks, *]

private theorem reverse_cons (n m : ℕ) (b : Bool) :
    reverseBits (n+1) (Nat.bit b m) = 2^n*b.toNat + reverseBits n m := by
  rw [reverseBits, Nat.testBit_bit_zero, Nat.bit_div_two]

private theorem coveredMask {len goals allow n h lo rev s}
    (proof : MaskBatch len goals allow n h lo rev s) {m : ℕ} (member : m ∈ holeMasks n h) :
    Available len (min (lo+s*m) (rev+reverseBits n m)) goals allow := by
  induction proof generalizing m with
  | leaf n lo rev s cert =>
    obtain rfl : m=0 := by simpa [zeros] using member
    simpa [reverse_zero] using cert
  | empty => simp [holeMasks] at member
  | fork n h lo rev s _ _ left right =>
    rcases List.mem_append.mp member with hm | hm
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      rw [reverse_cons, Bool.toNat_false, Nat.mul_zero, Nat.zero_add]
      rw [show s * Nat.bit false v = (2*s)*v by rw [Nat.bit_false]; ring]
      exact left hv
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      rw [reverse_cons, Bool.toNat_true, Nat.mul_one, ← Nat.add_assoc rev]
      rw [show lo+s*Nat.bit true v = lo+s+(2*s)*v by rw [Nat.bit_true]; ring]
      exact right hv

private theorem from_rep {n m q u : ℕ} {kind : ScoreKind}
    (bound : ShortFixedSemanticBound kind n q u (min m (reverseBits n m))) :
    ShortFixedSemanticBound kind n q u m := by
  rcases le_total m (reverseBits n m) with left | right
  · rwa [min_eq_left left] at bound
  · rw [min_eq_right right] at bound
    exact fixed_mirror bound (fun i => reverse_bit i.isLt m)

theorem batchDirect {n h q u : ℕ} {goals : List (Bool × ℕ × ℕ)} {joint : Bool}
    (family : MaskBatch n goals false n h 0 0 1) (entry : (joint,q,u) ∈ goals) :
    BoundForRows (target joint n q u).kind q n h u := by
  apply holeMasks_boundForRows
  intro m hm
  have cert := coveredMask family hm
  simp only [Nat.one_mul,Nat.zero_add] at cert
  cases cert with
  | direct _ h => exact from_rep (acceptedDirect h entry)

private theorem count_eq_sum (n mask : ℕ) :
    shortMaskCount n mask = ∑ i ∈ Finset.range n, (mask.testBit i).toNat := by
  induction n with
  | zero => simp [shortMaskCount]
  | succ n ih =>
    simpa only [shortMaskCount,List.range_succ,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,Finset.sum_range_succ] using
      congrArg (· + (mask.testBit n).toNat) ih

theorem batchAfter {n h q u : ℕ} (family : MaskBatch (n+1) [(false,q,u)] true (n+1) h 0 0 1)
    (prev : BoundForRows .single q n h u) (hq : q ≤ n) :
    BoundForRows .single q (n+1) h u := by
  apply holeMasks_boundForRows
  intro m hm
  have cert := coveredMask family hm
  simp only [Nat.one_mul,Nat.zero_add] at cert
  apply from_rep
  cases cert with
  | direct _ c => exact acceptedDirect c (joint := false) (by simp)
  | after c =>
    have count := (mem_holeMasks.mp hm).2
    have same : shortMaskCount (n+1) (reverseBits (n+1) m) = shortMaskCount (n+1) m := by
      rw [count_eq_sum,count_eq_sum,← Finset.sum_range_reflect (fun i => (m.testBit i).toNat) (n+1)]
      exact Finset.sum_congr rfl (fun i hi => congrArg Bool.toNat (reverse_bit (Finset.mem_range.mp hi) m))
    rcases le_total m (reverseBits (n+1) m) with a | a
    · exact acceptedAfter c prev hq (by rwa [min_eq_left a])
    · exact acceptedAfter c prev hq (by rwa [min_eq_right a,same])

end Erdos197Density.Rows.ShortCover.WalkTable

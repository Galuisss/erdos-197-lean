import Erdos197Density.Rows.ShortCoverWalk.Splits

namespace Erdos197Density.Rows.ShortCover.WalkTable
open Leaves Packed

theorem select_bit {w n x iw off base i : ℕ} (hn : n≤w) (hi : i<n) (c : ℕ) :
    (select c w n x iw off base).testBit i =
      c.testBit (w*field x iw (off+i) base 6+i) := by
  have step (j p : ℕ) (bound : p+2^j ≤ 64) :
      (selectPlanes c w n x iw off base j).testBit (w*p+i) =
        c.testBit (w*(p+field x iw (off+i) base j)+i) := by
    induction j generalizing p with
    | zero => simp [selectPlanes,field,readBits]
    | succ j ih =>
      let col_ := col x iw n (base+j) off
      have lim : col_ < 2^w := (Nat.and_le_right (n := x >>> (iw*(base+j)+off))).trans_lt
        ((Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) hn))
      have pick : (repeatPow w 6 col_).testBit (w*p+i) = x.testBit (iw*(base+j)+(off+i)) := by
        rw [repeat_bit lim 6 p i (by change p<64; have := Nat.two_pow_pos (j+1); omega) (by omega)]
        simp [col_,col_bit,hi,Nat.add_assoc]
      have left := ih p (by rw [pow_succ] at bound; omega)
      have right := ih (p+2^j) (by rw [pow_succ] at bound; omega)
      have sh : (w <<< j)+(w*p+i) = w*(p+2^j)+i := by rw [Nat.shiftLeft_eq]; ring
      rw [selectPlanes,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,
        pick,sh,left,right]
      change _ = c.testBit (w*(p+readBits _ (j+1))+i)
      rw [read_succ]
      by_cases e : x.testBit (iw*(base+j)+(off+i)) = true
      · simp [e,field,Nat.add_assoc]
      · simp [e,field]
  have atZero := step 6 0 (by decide)
  simpa [select,Nat.testBit_and,Nat.testBit_two_pow_sub_one,hi] using atZero

end Erdos197Density.Rows.ShortCover.WalkTable

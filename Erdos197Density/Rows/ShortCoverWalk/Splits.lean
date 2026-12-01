import Erdos197Density.Rows.ShortCoverWalk.Columns

namespace Erdos197Density.Rows.ShortCover.WalkTable
open Packed Leaves Wire

theorem field_ext {x w i j start k : ℕ}
    (h : ∀ p < k, x.testBit (w*(start+p)+i) = x.testBit (w*(start+p)+j)) :
    field x w i start k = field x w j start k := by
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p<k <;> simp [field, readBits_bit,hp,h p]

theorem read_succ (f : ℕ → Bool) (k : ℕ) :
    readBits f (k+1) = (if f k then 2^k else 0) + readBits f k := by
  rw [readBits]
  have high : 2^k + readBits f k = 2^k ||| readBits f k := by
    simpa using Nat.two_pow_add_eq_or_of_lt (readBits_lt f k) 1
  cases f k <;> simp [high]

private theorem less_bit (w x a off k i : ℕ) (ha : a.testBit i = true) :
    (lessPlanes w x a off k).testBit i =
      decide (field x w (off+i) 0 k < field x w i 0 k) := by
  induction k with
  | zero => simp [lessPlanes,field,readBits]
  | succ k ih =>
    have h₁ := readBits_lt (fun p => x.testBit (w*(0+p)+(off+i))) k
    have h₂ := readBits_lt (fun p => x.testBit (w*(0+p)+i)) k
    simp only [lessPlanes,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_shiftRight,
      ih,ha,Bool.true_and,field,read_succ,Nat.zero_add,Nat.add_assoc] at *
    cases x.testBit (w*k+i) <;> cases x.testBit (w*k+(off+i)) <;> simp_all <;> omega

theorem earlier {w x a off k i : ℕ} (h : idLess w k x a off = true) (ha : a.testBit i = true) :
    field x w (off+i) 0 k < field x w i 0 k := by
  have e : lessPlanes w x a off k = a := eq_of_beq h
  exact of_decide_eq_true (by rw [← less_bit _ _ _ _ _ _ ha, e, ha])

private theorem any_col {w n a k i : ℕ} (hi : i<n) (h : (orCols w n a k).testBit i = true) :
    ∃ p < k, a.testBit (w*p+i) = true := by
  induction k with
  | zero => simp [orCols] at h
  | succ k ih =>
    simp only [orCols,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with v | v
    · exact ⟨k,by omega,by simpa [Nat.testBit_shiftRight,hi,Nat.mul_comm k] using v⟩
    · obtain ⟨p,hp,hv⟩ := ih v
      exact ⟨p,by omega,hv⟩

private theorem disjoint_col {w n a k seen i : ℕ} (hi : i<n)
    (h : disjointCols w n a k seen = true) :
    (∀ p < k, a.testBit (w*p+i) = true → seen.testBit i = false) ∧
    (∀ p < k, ∀ q < k, a.testBit (w*p+i) = true → a.testBit (w*q+i) = true → p=q) := by
  induction k generalizing seen with
  | zero => simp
  | succ k ih =>
    let c := (a >>> (k*w)) &&& (2^n-1)
    obtain ⟨dis,tail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hs,hu⟩ := ih tail
    have bit : c.testBit i = a.testBit (w*k+i) := by simp [c,Nat.testBit_shiftRight,hi,Nat.mul_comm k]
    have old (p) (hp : p<k) (hv : a.testBit (w*p+i) = true) :
        seen.testBit i = false ∧ a.testBit (w*k+i) = false := by
      have eq := hs p hp hv
      change (seen ||| c).testBit i = false at eq
      simpa only [Nat.testBit_or,bit,Bool.or_eq_false_iff] using eq
    constructor
    · intro p hp hv
      rcases Nat.lt_or_ge p k with hp' | hp'
      · exact (old p hp' hv).1
      · obtain rfl : p=k := by omega
        have he : c &&& seen = 0 := eq_of_beq dis
        have hh := congrArg (fun z : ℕ => z.testBit i) he
        simpa [bit,hv] using hh
    · intro p hp q hq v z
      by_cases a₁ : p<k <;> by_cases a₂ : q<k
      · exact hu p a₁ q a₂ v z
      · obtain rfl : q=k := by omega
        have := (old p a₁ v).2; simp_all
      · obtain rfl : p=k := by omega
        have := (old q a₂ z).2; simp_all
      · omega

theorem addr_lt {p len r w : ℕ} (hp : p<len) (hr : r<w) : w*p+r < w*len :=
  calc w*p+r < w*(p+1) := by rw [Nat.mul_succ]; omega
       _ ≤ _ := Nat.mul_le_mul_left _ hp

private theorem plane {w len off p r x : ℕ} (hp : p<len) (hr : r<w) :
    (slice x w off len).testBit (w*p+r) = x.testBit (w*(off+p)+r) := by
  simp [slice_bit,addr_lt hp hr,Nat.mul_add,Nat.add_assoc]

private theorem subset_at {u v j : ℕ} (h : sub u v = true) (hj : u.testBit j = true) :
    v.testBit j = true := bit_of_subset h hj

theorem refine_split {w n len k lg act x i : ℕ} (hw : 3*n ≤ w) (hi : i<n)
    (hsize : len ≤ 2^lg) (hact : act < 2^w) (ht : act.testBit i = true)
    (hc : splitsOK w n len k lg act x = true) :
    ∃ p < len, ∀ {marks : ℕ → Bool} {color : Bool}, (cube x w k len i).Matches marks color →
      ((marks p = color → (cube x w k len (n+i)).Matches marks color) ∧
       (marks p ≠ color → (cube x w k len (2*n+i)).Matches marks color)) := by
  let ar := repeatPow w lg act
  let y := slice x w k len
  let f := slice x w (k+len) len
  let ly := ar &&& (y >>> n)
  let lf := ar &&& (f >>> n)
  let ry := ar &&& (y >>> (2*n))
  let rf := ar &&& (f >>> (2*n))
  let extra := ly ^^^ (ly &&& y)
  change (((extra == (rf ^^^ (rf &&& f)) && sub lf f && sub ry y) &&
    disjointCols w n extra len 0) && (orCols w n extra len == act)) = true at hc
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨he,hl⟩,hr⟩,hd⟩,ho⟩ := hc
  obtain ⟨p,hp,ep⟩ := any_col hi (ho ▸ ht)
  have unique := (disjoint_col hi hd).2
  have ri : i<w := by omega
  have rl : n+i<w := by omega
  have rr : 2*n+i<w := by omega
  have ar_on {j : ℕ} (hj : j<len) : ar.testBit (w*j+i) = true :=
    (repeat_bit hact lg j i (by omega) ri).trans ht
  have restrict {s j : ℕ} (hj : j<len) (off : ℕ) (hoff : s+i<w) :
      (ar &&& ((slice x w off len) >>> s)).testBit (w*j+i) = x.testBit (w*(off+j)+(s+i)) := by
    rw [Nat.testBit_and, ar_on hj, Bool.true_and, Nat.testBit_shiftRight,
      show s+(w*j+i)=w*j+(s+i) by omega, plane hj hoff]
  have bits {s j : ℕ} (hj : j<len) (off : ℕ) :
      (field x w s off len).testBit j = x.testBit (w*(off+j)+s) := by simp [field,readBits_bit,hj]
  have inlen {s j off : ℕ} (h : (field x w s off len).testBit j = true) : j<len := by
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp ((readBits_bit _ _ _).symm ▸ h)).1
  have yes {j : ℕ} (hj : j<len) (hv : (field x w (n+i) k len).testBit j = true) :
      (field x w i k len).testBit j = true ∨ j=p := by
    by_cases a : (field x w i k len).testBit j = true
    · exact Or.inl a
    · rw [bits hj k] at hv a
      have e : extra.testBit (w*j+i) = true := by
        simp [extra, Nat.testBit_xor, Nat.testBit_and, show ly.testBit (w*j+i) = true from
          (restrict hj k rl).trans hv, y,plane hj ri,a]
      exact Or.inr (unique j hj p hp e ep)
  have no {j : ℕ} (hj : j<len) (hv : (field x w (2*n+i) (k+len) len).testBit j = true) :
      (field x w i (k+len) len).testBit j = true ∨ j=p := by
    by_cases a : (field x w i (k+len) len).testBit j = true
    · exact Or.inl a
    · rw [bits hj (k+len)] at hv a
      have e : extra.testBit (w*j+i) = true := by
        rw [he]
        simp [Nat.testBit_xor,Nat.testBit_and, show rf.testBit (w*j+i) = true from
          (restrict hj (k+len) rr).trans hv,f,plane hj ri,a]
      exact Or.inr (unique j hj p hp e ep)
  refine ⟨p,hp,?_⟩
  intro marks color hm
  constructor
  · intro hmark
    constructor
    · intro j h
      rcases yes (inlen h) h with v | rfl
      · exact hm.1 _ v
      · exact hmark
    · intro j h
      have hj := inlen h
      have z := subset_at hl ((restrict hj (k+len) rl).trans ((bits hj _).symm.trans h))
      exact hm.2 j ((bits hj _).trans ((plane hj ri).symm.trans z))
  · intro hmark
    constructor
    · intro j h
      have hj := inlen h
      have z := subset_at hr ((restrict hj k rr).trans ((bits hj _).symm.trans h))
      exact hm.1 j ((bits hj _).trans ((plane hj ri).symm.trans z))
    · intro j h
      rcases no (inlen h) h with v | rfl
      · exact hm.2 _ v
      · exact Bool.eq_not_of_ne hmark

end Erdos197Density.Rows.ShortCover.WalkTable

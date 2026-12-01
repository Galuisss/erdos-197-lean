import Erdos197Density.Rows.ShortCoverWalk.Trace
import Erdos197Density.Rows.ShortCoverWalk.WordSound
import Erdos197Density.Rows.ShortCoverWalk.GeometrySound

namespace Walk.Trace
open Erdos197Density Erdos197Density.Rows Erdos197Density.Rows.ShortCover
open Erdos197Density.Rows.ShortCover.WalkTable Word

theorem fold_bits {α : Type*} (f : α → ℕ) (xs : List α) (a i : ℕ) :
    (xs.foldl (fun z p => z ||| 2^(f p)) a).testBit i = true ↔
      a.testBit i = true ∨ ∃ p ∈ xs, f p = i := by
  induction xs generalizing a with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons,ih,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq,List.mem_cons]
    grind

private theorem one_bit {d : Data} {i : ℕ} (h : i<d.count) : (ones d).testBit i = true := by
  simp [ones,Nat.testBit_two_pow_sub_one,h]

private theorem eq_bit {d : Data} {i : ℕ} (h : i<d.count) (x y : Word) :
    (eqv d x y).testBit i = true ↔ value i x = value i y := by
  simp [eqv,Nat.testBit_xor,one_bit h,mismatch_bit]

private theorem lt_bit (d : Data) {i : ℕ} (h : i<d.count) (x y : Word) :
    (lt d x y).testBit i = true ↔ value i x < value i y := by
  rw [lt,le_bit _ _ (one_bit h)]
  simp only [Nat.zero_testBit,Bool.not_false,Bool.toNat_true]
  exact ⟨of_decide_eq_true,fun v => decide_eq_true (show value i x + 1 ≤ value i y from v)⟩

private theorem le_true (d : Data) {i : ℕ} (h : i<d.count) (x y : Word) :
    (atMost d x y).testBit i = true ↔ value i x ≤ value i y := by
  simp [atMost,le_bit _ _ (one_bit h),one_bit h]

private theorem choose_value (d : Data) {i : ℕ} (h : i<d.count) (b : ℕ) (x y : Word) :
    value i (choose d b x y) = if b.testBit i then value i x else value i y := by
  simp only [choose,value_add,value_mask,Nat.testBit_xor,one_bit h,Nat.zero_testBit,Bool.toNat_false,
    Nat.add_zero]
  cases b.testBit i <;> simp

private theorem previous (x : Word) (i : ℕ) : value (i+1) (prev x) = value i x := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    change ((a <<< 1).testBit (i+1)).toNat + 2*value (i+1) (prev xs) = _
    simp [ih,value,Nat.testBit_shiftLeft]

private theorem odd_head (x : Word) (i : ℕ) (h : (x.headD 0).testBit i = true) : Odd (value i x) := by
  cases x with
  | nil => simp at h
  | cons a xs => exact ⟨value i xs, by simpa [value,show a.testBit i = true from h] using
                                         (Nat.add_comm 1 (2*value i xs))⟩

private theorem sub_at {a b i : ℕ} (h : sub a b = true) (hi : a.testBit i = true) :
    b.testBit i = true := bit_of_subset h hi

def point (d : Data) (i slot : ℕ) : Comparison :=
  (value i (position d slot),value i (position d (slot+1)))

theorem point_eq {d : Data} {i : ℕ} (hi : i<d.count) (slot : ℕ) :
    point d i slot = pairAt d.keys d.width i (6*slot) := by
  simp [point,position,pairAt,value_read,hi,Nat.mul_succ]

private theorem link_iff {d : Data} {i : ℕ} (hi : i<d.count) :
    (links d).testBit i = true ↔ point d i 0 ≠ point d i 2 := by
  have e₀ := eq_bit hi (position d 0) (position d 2)
  have e₁ := eq_bit hi (position d 1) (position d 3)
  simp only [links,Nat.testBit_xor,one_bit hi,Nat.testBit_and,point,Prod.mk.injEq]
  generalize (eqv d (position d 0) (position d 2)).testBit i = b at e₀ ⊢
  generalize (eqv d (position d 1) (position d 3)).testBit i = c at e₁ ⊢
  cases b <;> cases c <;> simp_all


set_option maxHeartbeats 1200000 in
private theorem missing_at {d : Data} {holes : ℕ} {missing : List ℕ}
    (hm : missing.foldl (fun z p => z ||| 2^p) 0 = holes)
    (check : missing.zipIdx.all (fun (p,j) => holeOK d p j) = true) {p : ℕ}
    (hp : holes.testBit p = true) : ∃ j, p ∈ missing ∧ holeOK d p j = true := by
  rw [← hm] at hp
  have h := (fold_bits id missing 0 p).mp hp
  have memp : p ∈ missing := by
    obtain ⟨v,hv,e⟩ := h.resolve_left (by simp)
    exact (show v=p from e) ▸ hv
  have mem : p ∈ missing.zipIdx.map Prod.fst := by rw [List.zipIdx_map_fst]; exact memp
  obtain ⟨⟨v,j⟩,hj,e⟩ := List.mem_map.mp mem
  change v=p at e
  subst v
  have ok := List.all_eq_true.mp check (p,j) hj
  exact ⟨j,memp,ok⟩

private theorem positions {d : Data} {len holes : ℕ} {missing : List ℕ}
    (hl : len<64) (hm : missing.foldl (fun z p => z ||| 2^p) 0 = holes)
    (hb : ∀ p ∈ missing, p<64) (hp : positionsOK d len = true)
    (hh : missing.zipIdx.all (fun (p,j) => holeOK d p j) = true)
    {i : ℕ} (hi : i<d.count) :
    (point d i 0).1 ∈ MaskPresent len holes ∧ (point d i 0).2 ∈ MaskPresent len holes := by
  have bounds := sub_at hp (one_bit hi)
  simp only [Nat.testBit_and,Bool.and_eq_true_iff,lt_bit d hi,value_constant _ _ _ _ (one_bit hi),
    show len % 2^6 = len from Nat.mod_eq_of_lt hl] at bounds
  have excluded (p : ℕ) (h : holes.testBit p = true) :
      (point d i 0).1 ≠ p ∧ (point d i 0).2 ≠ p := by
    obtain ⟨j,hp,hj⟩ := missing_at hm hh h
    have z := sub_at (Bool.and_eq_true_iff.mp hj).1 (one_bit hi)
    change value i (position d 0) ≠ p ∧ value i (position d 1) ≠ p
    simpa only [Nat.testBit_and,Bool.and_eq_true_iff,mismatch_bit,decide_eq_true_eq,
      value_constant _ _ _ _ (one_bit hi), Nat.mod_eq_of_lt (show p < 2^6 from hb p hp)] using z
  exact ⟨⟨bounds.1.1, Bool.eq_false_of_not_eq_true (fun h => (excluded _ h).1 rfl)⟩,
         ⟨bounds.1.2, Bool.eq_false_of_not_eq_true (fun h => (excluded _ h).2 rfl)⟩⟩


private theorem reflected {S : Set ℕ} {rank : ℕ → ℕ} (ha : Admissible S rank)
    {p q : Comparison} {a b d i : ℕ} (f dir : Bool) (hp : p.1 ∈ S ∧ p.2 ∈ S)
    (hb : Odd b) (hd : 0 < d) (hi : i ≤ b) (row : ∀ j ≤ b, a+2*j*d ∈ S)
    (cen : (if f then p.1 else p.2) = a+b*d)
    (old : (if f then q.1 else q.2) = a+b*d)
    (base : (if dir then (if f then q.2 else q.1) else (if f then p.2 else p.1)) = a)
    (pt : (if dir then (if f then p.2 else p.1) else (if f then q.2 else q.1)) = a+2*i*d) :
    SameComparison rank p q := by
  have hc : a+b*d ∈ S := by rw [← cen]; cases f <;> simp [hp]
  have rel := sameComparison_reflection ha a b d i hb hd hc row hi
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  cases f <;> cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] at cen old base pt <;>
    simp only [cen,old,base,pt] <;> first | exact rel | exact rel.symm | exact rel.flip true | exact (rel.flip true).symm

set_option maxHeartbeats 1500000 in
theorem firstHalf {d : Data} {len holes : ℕ} {missing : List ℕ} {rank : ℕ → ℕ}
    (ha : Admissible (MaskPresent len holes) rank) (hc : check d len holes missing = true)
    {i : ℕ} (hi : i<d.count) :
    (point d i 0).1 ∈ MaskPresent len holes ∧ (point d i 0).2 ∈ MaskPresent len holes ∧
      SameComparison rank (point d i 0) (point d i 2) := by
  simp only [check,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl,_⟩,hm⟩,small⟩,_⟩,hp⟩,hz⟩,hr⟩,hh⟩ := hc
  have hb (p) (h : p ∈ missing) : p < 64 := of_decide_eq_true (List.all_eq_true.mp small p h)
  have lenBound : len < 64 := by omega
  have present {r} (h : r<d.count) := positions lenBound hm hb hp hh h
  refine ⟨(present hi).1,(present hi).2, Walk.walk_sound (rank := rank) (pair := fun j => point d j 0)
    (root := fun j => point d j 2) ?_ ?_ i hi⟩
  · intro h
    by_contra bad
    exact Bool.noConfusion ((hz.symm.trans ((link_iff h).mpr bad)))
  · intro j hj
    by_cases same : point d (j+1) 0 = point d (j+1) 2
    · exact Or.inl same
    right
    have link := (link_iff hj).mpr same
    have cond := sub_at hr link
    simp only [Nat.testBit_and,Bool.and_eq_true_iff,eq_bit hj,previous,mismatch_bit,
      decide_eq_true_eq,le_true d hj,lt_bit d hj,choose_value d hj,value_constant _ _ _ _ (one_bit hj),
      Nat.mod_eq_of_lt (show len < 2^6 from lenBound),value_add,value_mul,Word.value,
      Nat.zero_testBit,Bool.toNat_false,Nat.zero_add,Nat.add_zero] at cond
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rootX,rootY⟩,odd⟩,positive⟩,index⟩,far⟩,center⟩,oldCenter⟩,base⟩,pt⟩ := cond
    refine ⟨Prod.ext rootX rootY,?_⟩
    apply reflected (p := point d (j+1) 0) (q := point d j 0)
      (a := value (j+1) (argument d 0)) (b := value (j+1) (argument d 6))
      (d := value (j+1) (argument d 12)) (i := value (j+1) (argument d 18)) ha
      ((argument d 24 1).headD 0 |>.testBit (j+1)) ((argument d 25 1).headD 0 |>.testBit (j+1))
      (present hj) (odd_head _ _ odd) (Nat.pos_of_ne_zero (of_decide_eq_true positive)) index
      _ center oldCenter base (by simpa only [point,Nat.mul_assoc] using pt)
    intro m hm'
    let a := value (j+1) (argument d 0)
    let b := value (j+1) (argument d 6)
    let step := value (j+1) (argument d 12)
    change a + 2*m*step ∈ MaskPresent len holes
    have bound : a + 2*(b*step) < len := far
    change m ≤ b at hm'
    have mul_le := Nat.mul_le_mul_right step hm'
    refine ⟨by rw [Nat.mul_assoc]; omega,?_⟩
    apply Bool.eq_false_of_not_eq_true
    intro missingPoint
    obtain ⟨ix,mem,valid⟩ := missing_at hm hh missingPoint
    have h := sub_at (Bool.and_eq_true_iff.mp valid).2 link
    have hp' : a+2*m*step < 2^6 := hb _ mem
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true_iff,lt_bit d hj,
      value_constant _ _ _ _ (one_bit hj),Nat.mod_eq_of_lt hp',value_add,value_mul,Word.value,
      Nat.zero_testBit,Bool.toNat_false,Nat.zero_add,Nat.add_zero] at h
    apply Walk.misses_sound (p := a+2*m*step) (a := a) (b := b) (d := step) _ hm' rfl
    change a+2*m*step < a ∨ a+2*b*step < a+2*m*step ∨ _
    rcases h with (below | above) | ⟨lo,high⟩
    · exact Or.inl below
    · exact Or.inr (Or.inl (by simpa only [a,b,step,Nat.mul_assoc] using above))
    · refine Or.inr (Or.inr ⟨value (j+1) (argument d (26+6*ix)),?_,?_⟩)
      · simpa [a,step,Nat.mul_assoc] using lo
      · simpa [a,step,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc] using high

end Walk.Trace

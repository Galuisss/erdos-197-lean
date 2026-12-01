import Erdos197Density.Rows.ShortCoverWalk.Cycles
import Erdos197Density.Rows.ShortCoverWalk.Scores
import Erdos197Density.Rows.ShortCoverInherit

/-! Kernel-checked packed short covers, including direct and inherited entry points. -/
namespace Erdos197Density.Rows.ShortCover.WalkTable
open Walk Leaves

def target (joint : Bool) (n q u : ℕ) : Target := ⟨if joint then .joint else .single,n,q,u⟩

theorem bounds {t : Inputs} (checked : t.checks = true) {joint : Bool} {q u : ℕ}
    (entry : (joint,q,u) ∈ t.goals) : (family t).Bounds (target joint t.len q u) t.holes := by
  intro rank ha marks cut hp i hi color hm
  obtain ⟨⟨⟨⟨shape,splits⟩,paths⟩,longs⟩,scores⟩ := by
    simpa only [Inputs.checks,Bool.and_eq_true_iff] using checked
  have bound (i) (hi : i<t.n) (hm : ((family t).cube i).Matches marks color) :
      indexIntegerScore (target joint t.len q u).kind (shortMaskRow t.holes marks) t.len q ≤ u := by
    generalize hsize : key t i = v
    induction v using Nat.strong_induction_on generalizing i with
    | h v ih =>
      by_cases split : t.split.testBit i = true
      · have ne : t.split ≠ 0 := fun e => by simp [e] at split
        have ok := (Bool.or_eq_true_iff.mp splits).resolve_left (fun e => ne (eq_of_beq e))
        obtain ⟨j,hj,lt,match_⟩ := split_children shape ok hi split hm
        exact ih _ (lt.trans_eq hsize) j hj match_ rfl
      have active (h : (t.cycle ||| t.long).testBit i = true) : t.paths = true :=
        (Bool.or_eq_true_iff.mp paths).resolve_left (fun e => by rw [eq_of_beq e] at h; simp at h)
      by_cases cycle : t.cycle.testBit i = true
      · exact False.elim (opposed_false shape (active (by simp [cycle])) hi cycle ha hp hm)
      by_cases long : t.long.testBit i = true
      · exact False.elim (long_false (active (by simp [long])) long longs ha hp hm)
      have on_ : t.activeScores.testBit i = true := by
        simp [Inputs.activeScores,Inputs.full,Inputs.used,Nat.testBit_xor,hi,split,cycle,long]
      have width := (shape_parts shape).2.1
      have row {off p : ℕ} (h : p<t.len) :
          (slice t.cubes t.w off t.len).testBit (t.w*p+i) =
            (field t.cubes t.w i off t.len).testBit p := by
        simp [slice_bit,addr_lt h (show i<t.w by omega),field,readBits_bit,h,Nat.mul_add,Nat.add_assoc]
      have cert := List.all_eq_true.mp scores _ entry
      exact (scoreUpper_sound hm _ _ _ _).trans
        (score_sound hi (fun _ h => row h) (fun _ h => row h) on_ cert)
  exact bound i hi hm

theorem direct (j : Job) (checked : j.check = true) (start : j.inherited = false)
    {joint : Bool} {q u : ℕ} (entry : (joint,q,u) ∈ j.data.goals) :
    ShortFixedSemanticBound (target joint j.data.len q u).kind j.data.len q u j.data.holes := by
  obtain ⟨nodes,root⟩ := Bool.and_eq_true_iff.mp checked
  simp only [Job.starts,start,Bool.false_eq_true,ite_false] at root
  obtain ⟨⟨i,_,_⟩,_,ok⟩ := List.any_eq_true.mp root
  obtain ⟨size,sub⟩ := Bool.and_eq_true_iff.mp ok
  exact CubeFamily.fixedOfBounds (bounds nodes entry) (of_decide_eq_true size) sub

private theorem end_repr (n q : ℕ) (a b c d : Bool) :
    Boundary.endBits n q a b c d = ((endCube n q a b c d).yes,(endCube n q a b c d).no) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem at_bool {f : Bool → Bool} (h : [false,true].all f = true) (b : Bool) :
    f b = true := List.all_eq_true.mp h b (by cases b <;> simp)

private theorem closed_roots (t : Inputs) (roots : List (ℕ × ℕ × ℕ)) {n q : ℕ}
    (h : Boundary.endRootsCached t.cubes t.w t.n t.k (n+1) q t.holes roots = true)
    (len : t.len = n+1) : (family t).EndsCovered (roots.map Prod.fst) n q t.holes := by
  intro a b c d left right disjoint
  obtain ⟨checked,all⟩ := Bool.and_eq_true_iff.mp h
  have row := at_bool (at_bool (at_bool (at_bool all a) b) c) d
  simp only [Nat.add_sub_cancel,end_repr,Bool.or_eq_true, Bool.and_eq_true_iff,Bool.not_eq_true',
    beq_iff_eq,bne_iff_ne] at row
  rcases row with (((l | r) | clash) | found)
  · exact False.elim ((left l.1.1 l.1.2) l.2)
  · exact False.elim ((right r.1.1 r.1.2) r.2)
  · exact False.elim (clash disjoint)
  · obtain ⟨⟨i,y,f⟩,mem,ok⟩ := List.any_eq_true.mp found
    have v := List.all_eq_true.mp checked _ mem
    obtain ⟨hi,eq⟩ := Bool.and_eq_true_iff.mp v
    have values : Boundary.cubeAt t.cubes t.w t.k (n+1) i = (y,f) := eq_of_beq eq
    have yes := congrArg Prod.fst values
    have no := congrArg Prod.snd values
    refine List.any_eq_true.mpr ⟨i,List.mem_map.mpr ⟨(i,y,f),mem,rfl⟩,Bool.and_eq_true_iff.mpr ⟨hi,?_⟩⟩
    change ((Wire.sub _ _ && Wire.sub _ _) || (Wire.sub _ _ && Wire.sub _ _)) = true
    change field _ _ _ _ _ = y at yes
    change field _ _ _ _ _ = f at no
    change ((Wire.sub (field t.cubes t.w i t.k t.len) _ && Wire.sub (field t.cubes t.w i (t.k+t.len) t.len) _) ||
      (Wire.sub (field t.cubes t.w i t.k t.len) _ && Wire.sub (field t.cubes t.w i (t.k+t.len) t.len) _)) = true
    rw [len,yes,no]
    exact ok

theorem inherited (j : Job) (checked : j.check = true) (start : j.inherited = true)
    {n q u h : ℕ} (len : j.data.len = n+1) (entry : j.data.goals = [(false,q,u)])
    (prev : BoundForRows .single q n h u) (hq : q ≤ n) (count : shortMaskCount (n+1) j.data.holes = h) :
    ShortFixedSemanticBound .single (n+1) q u j.data.holes := by
  obtain ⟨nodes,root⟩ := Bool.and_eq_true_iff.mp checked
  simp only [Job.starts,start,ite_true,entry,List.head?_cons,Option.map_some,Option.getD_some] at root
  have cover := closed_roots j.data j.roots (n := n) (q := q) (by simpa only [len] using root) len
  have every : (family j.data).Bounds ⟨.single,j.data.len,q,u⟩ j.data.holes :=
    bounds nodes (joint := false) (q := q) (u := u) (by simp [entry])
  rw [len] at every
  exact CubeFamily.fixedAfterOfBounds prev hq count every cover

theorem acceptedDirect {n holes : ℕ} {goals : List (Bool × ℕ × ℕ)} {joint : Bool} {q u : ℕ}
    (cert : Accepted n holes goals false) (entry : (joint,q,u) ∈ goals) :
    ShortFixedSemanticBound (target joint n q u).kind n q u holes := by
  obtain ⟨j,ok,rfl,rfl,rfl,mode⟩ := cert
  exact direct j ok mode entry

theorem acceptedAfter {n holes q u h : ℕ} (cert : Accepted (n+1) holes [(false,q,u)] true)
    (prev : BoundForRows .single q n h u) (hq : q ≤ n) (count : shortMaskCount (n+1) holes = h) :
    ShortFixedSemanticBound .single (n+1) q u holes := by
  obtain ⟨j,ok,len,rfl,goals,mode⟩ := cert
  exact inherited j ok mode len goals prev hq count

end Erdos197Density.Rows.ShortCover.WalkTable

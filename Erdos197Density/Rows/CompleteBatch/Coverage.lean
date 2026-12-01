import Erdos197Density.Rows.CompleteBatch.Check
import Erdos197Density.Rows.Generator

namespace Erdos197Density.Rows.CompleteBatch

private theorem sub_bit {a b i : ℕ} (h : Wire.sub a b = true) (hi : a.testBit i = true) :
    b.testBit i = true := by
  have eq := congrArg (fun z : ℕ => z.testBit i) (eq_of_beq h : a &&& b = a)
  simpa [Nat.testBit_and,hi] using eq

theorem mask_bit (t : Table) (i : ℕ) : t.mask.testBit i = decide (i<t.size) := by
  simp [Table.mask,Nat.testBit_two_pow_sub_one]

private theorem pair_orientation {s : ℕ} {w : Fin s → Bool} {orientation : Bool}
    (screen : ∀ p q : Fin s, p < q → Odd (q.val-p.val) →
      (q.val ≤ 2*p.val ∨ 2*q.val ≤ p.val+(s-1)) → w p ≠ w q →
      (w p = orientation ↔ p.val%2=0))
    {e o : ℕ} (he : e<s) (ho : o<s) (ev : e%2=0) (od : o%2=1)
    (reflected : max e o ≤ 2*min e o ∨ 2*max e o ≤ min e o+(s-1))
    (neq : w ⟨e,he⟩ ≠ w ⟨o,ho⟩) : w ⟨e,he⟩ = orientation := by
  by_cases lt : e<o
  · rw [max_eq_right lt.le,min_eq_left lt.le] at reflected
    exact (screen ⟨e,he⟩ ⟨o,ho⟩ lt (show Odd (o-e) from Nat.odd_iff.mpr (by omega)) reflected neq).mpr ev
  · have ol : o<e := by omega
    rw [max_eq_left ol.le,min_eq_right ol.le] at reflected
    have other := screen ⟨o,ho⟩ ⟨e,he⟩ ol (show Odd (e-o) from Nat.odd_iff.mpr (by omega)) reflected (Ne.symm neq)
    have no : w ⟨o,ho⟩ ≠ orientation := fun h => by have : o%2=0 := other.mp h; omega
    cases hw : w ⟨o,ho⟩ <;> cases hv : w ⟨e,he⟩ <;> cases orientation <;> simp_all

private theorem good_group {g : Group} {len w i : ℕ} (hw : RealizableWord len w)
    (ok : g.ok len = true) {col : Nat → Nat} (match_ : ∀ j<len, (col j).testBit i = w.testBit j) :
    ((g.flags col).1 &&& (g.flags col).2).testBit i = false := by
  simp only [Group.ok,Bool.and_eq_true_iff, decide_eq_true_eq] at ok
  obtain ⟨⟨step,reach⟩,edges⟩ := ok
  have inside (a : ℕ) (h : a<g.len) : g.start+g.step*a < len := by
    have := Nat.mul_le_mul_left g.step (show a ≤ g.len-1 by omega); omega
  let subword := traceWord w g.start g.step g.len
  have hsub := hw.trace g.start g.step g.len step inside
  obtain ⟨orientation,screen⟩ := of_decide_eq_true hsub.screen
  let compatible := fun (a : Nat × Nat) => (a.1.testBit i = true → orientation = true) ∧
                                      (a.2.testBit i = true → orientation = false)
  have fold (xs : List (Nat × Nat)) (allow : ∀ pair ∈ xs, pair ∈ g.edges) (a : Nat × Nat)
      (ha : compatible a) :
      compatible (xs.foldl (fun (ps : Nat × Nat) (e,o) =>
        let x := col (g.start+g.step*e)
        let y := col (g.start+g.step*o)
        (ps.1 ||| (x &&& (x ^^^ y)),ps.2 ||| (y &&& (x ^^^ y)))) a) := by
    induction xs generalizing a with
    | nil => exact ha
    | cons pair xs ih =>
      obtain ⟨e,o⟩ := pair
      have val := List.all_eq_true.mp edges _ (allow _ List.mem_cons_self)
      simp only [Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq,Bool.or_eq_true] at val
      obtain ⟨⟨⟨⟨he,ho⟩,ev⟩,od⟩,r⟩ := val
      have E : (col (g.start+g.step*e)).testBit i = subword.testBit e := by
        exact (match_ _ (inside e he)).trans (traceWord_testBit w g.start g.step g.len e he).symm
      have O : (col (g.start+g.step*o)).testBit i = subword.testBit o := by
        exact (match_ _ (inside o ho)).trans (traceWord_testBit w g.start g.step g.len o ho).symm
      have req (h : subword.testBit e ≠ subword.testBit o) : subword.testBit e = orientation :=
        pair_orientation screen he ho ev od r h
      apply ih (fun z hz => allow z (List.mem_cons_of_mem _ hz))
      obtain ⟨pa,pb⟩ := ha
      dsimp only [compatible]
      simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,E,O]
      cases eqe : subword.testBit e <;> cases eqo : subword.testBit o <;> simp_all
  have both := fold g.edges (fun _ h => h) (0,0) (by simp [compatible])
  change compatible (g.flags col) at both
  exact Bool.eq_false_of_not_eq_true (by
    intro bad
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (Nat.testBit_and .. ▸ bad)
    have p := both.1 x
    have q := both.2 y
    simp_all)

private theorem rejection_sound {groups : List Group} {len w i : ℕ} {c : Nat → Nat}
    (hw : RealizableWord len w) (ok : groups.all (fun g => g.ok len) = true)
    (hm : ∀ j<len, (c j).testBit i = w.testBit j) : (rejects c groups).testBit i = false := by
  have run (gs : List Group) (h : gs.all (fun g => g.ok len) = true) (acc : Nat)
      (ha : acc.testBit i = false) :
      (gs.foldl (fun z g => let (a,b) := g.flags c; z ||| (a &&& b)) acc).testBit i = false := by
    induction gs generalizing acc with
    | nil => exact ha
    | cons g gs ih =>
      obtain ⟨valid,rest⟩ := Bool.and_eq_true_iff.mp h
      apply ih rest
      rw [Nat.testBit_or,ha,good_group hw valid hm]
      rfl
  exact run groups ok 0 (Nat.zero_testBit ..)

private theorem copy_at (s : Move) (x j : ℕ) :
    (s.copy x).testBit j = if s.dest.testBit j then x.testBit (s.shift+j) else x.testBit j := by
  unfold Move.copy
  rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight]
  cases s.dest.testBit j <;> cases x.testBit (s.shift+j) <;> cases x.testBit j <;> rfl

private theorem move_origin {s : Move} {live i : ℕ} (h : (s.stay live &&& s.dest) == 0)
    (hi : live.testBit i = true) :
    ∃ j, (s.next live).testBit j = true ∧ ∀ x, (s.copy x).testBit j = x.testBit i := by
  by_cases moved : (s.dest <<< s.shift).testBit i = true
  · rw [Nat.testBit_shiftLeft,Bool.and_eq_true_iff] at moved
    obtain ⟨pos,dest⟩ := moved
    have le := of_decide_eq_true pos
    exact ⟨i-s.shift,by simp [Move.next,dest],fun x => by
      rw [copy_at,ite_eq_left dest,show s.shift+(i-s.shift)=i by omega]⟩
  · have stays : (s.stay live).testBit i = true := by
      simp [Move.stay,Nat.testBit_xor,Nat.testBit_and,hi,moved]
    have clear := congrArg (fun z : ℕ => z.testBit i) (eq_of_beq h : s.stay live &&& s.dest = 0)
    have off : s.dest.testBit i = false := by simpa [Nat.testBit_and,stays] using clear
    exact ⟨i,by simp [Move.next,stays],fun x => by simp [copy_at,off]⟩

private theorem route_origin {ss : List Move} {limit live i : ℕ} (h : movesOK limit live ss = true)
    (hi : live.testBit i = true) :
    ∃ j, limit.testBit j = true ∧ ∀ x, (route ss x).testBit j = x.testBit i := by
  induction ss generalizing live i with
  | nil => exact ⟨i,sub_bit h hi,fun _ => rfl⟩
  | cons s ss ih =>
    obtain ⟨safe,rest⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨k,hk,move⟩ := move_origin safe hi
    obtain ⟨j,hj,follow⟩ := ih rest hk
    exact ⟨j,hj,fun x => (follow (s.copy x)).trans (move x)⟩

def Contains (t : Table) (n word : ℕ) : Prop :=
  ∃ i < t.size, ∀ p<n, (t.col p).testBit i = word.testBit p

private theorem half_contains {n : ℕ} {prev next : Table} {b : Bool} {off count w i : ℕ}
    {half : Half} (hc : half.check n prev next b off count = true) (limit : off+count≤next.size)
    (hw : RealizableWord (n+1) w) (hi : i<prev.size) (last : w.testBit n=b)
    (hprev : ∀ p<n, (prev.col p).testBit i = w.testBit p) : Contains next (n+1) w := by
  simp only [Half.check,Bool.and_eq_true_iff,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨groups,cover⟩,routing⟩,top⟩,cols⟩ := hc
  have active : prev.mask.testBit i = true := by simp [mask_bit,hi]
  have match_ (p) (hp : p<n+1) : (prev.candidate n b p).testBit i = w.testBit p := by
    by_cases small : p<n
    · simpa [Table.candidate,small] using hprev p small
    · obtain rfl : p=n := by omega
      cases b <;> simp [Table.candidate,last,active]
  have good := rejection_sound hw groups match_
  have take := sub_bit cover active
  rw [Nat.testBit_or,good,Bool.or_false] at take
  obtain ⟨j,hj,move⟩ := route_origin routing take
  have lt : j<count := by simpa [Nat.testBit_two_pow_sub_one] using hj
  refine ⟨off+j,by omega,?_⟩
  intro p hp
  rcases Nat.lt_or_ge p n with early | late
  · have check := eq_of_beq (List.all_eq_true.mp cols p (List.mem_range.mpr early))
    have bit := congrArg (fun z : ℕ => z.testBit j) check
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,hj,Bool.and_true,Nat.zero_testBit,
      move,hprev p early] at bit
    have e : w.testBit p = (next.col p).testBit (off+j) := by simpa using bit
    exact e.symm
  · obtain rfl : p=n := by omega
    have h := congrArg (fun z : ℕ => z.testBit j) top
    cases b <;> simpa [Nat.testBit_shiftRight,hj,lt,last] using h

theorem reachable_sound {n : ℕ} {t : Table} (h : Reachable n t) {w : ℕ} (hw : RealizableWord n w) :
    Contains t n w := by
  induction h generalizing w with
  | seed => exact ⟨0,by decide,fun _ h => False.elim (by omega)⟩
  | @next n prev next hp link ih =>
    obtain ⟨cut,lo,hi,ok⟩ := link
    obtain ⟨⟨size,left⟩,right⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
    have le := of_decide_eq_true size
    obtain ⟨i,hIndex,bits⟩ := ih (hw.prefix n (by omega))
    have hprev (p) (j : p<n) : (prev.col p).testBit i = w.testBit p := by
      simpa [Nat.testBit_mod_two_pow,j] using bits p j
    cases last : w.testBit n
    · exact half_contains left (by omega) hw hIndex last hprev
    · exact half_contains right (by omega) hw hIndex last hprev

end Erdos197Density.Rows.CompleteBatch

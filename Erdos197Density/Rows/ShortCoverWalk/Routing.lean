import Erdos197Density.Rows.ShortCoverWalk.Tables
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

namespace Wire

def joined (stages : List Stage) (readsAfter col : Nat) : Bool :=
  let v := route stages col
  (readsAfter &&& (v ^^^ (v <<< 1))) == 0

def Stage.index (s : Stage) (i : Nat) : Nat :=
  if s.m.testBit i then i+s.d else if (s.m <<< s.d).testBit i then i-s.d else i

theorem disjoint {s : Stage} {w i : Nat} (h : s.ok w = true) :
    ¬ (s.m.testBit i = true ∧ (s.m <<< s.d).testBit i = true) := by
  have hz : (s.m &&& (s.m <<< s.d)) = 0 := eq_of_beq (Bool.and_eq_true_iff.mp h).1
  have hh := congrArg (fun x : Nat => x.testBit i) hz
  simp only [Nat.testBit_and, Nat.zero_testBit] at hh
  intro ⟨a,b⟩
  simp [a,b] at hh

theorem Stage.bit_apply_disjoint (s : Stage) (x i : Nat)
    (sep : ¬ (s.m.testBit i = true ∧ (s.m <<< s.d).testBit i = true)) :
    (s.apply x).testBit i = x.testBit (s.index i) := by
  rw [Nat.testBit_shiftLeft] at sep
  unfold Stage.apply Stage.index
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  by_cases hi : s.d ≤ i
  · have hi' : s.d + (i-s.d) = i := by omega
    simp only [hi, decide_true, Bool.true_and, hi', Nat.add_comm s.d i] at *
    cases a : s.m.testBit i <;> cases b : s.m.testBit (i-s.d) <;>
      simp_all <;> cases x.testBit i <;> cases x.testBit (i+s.d) <;> cases x.testBit (i-s.d) <;> rfl
  · simp only [hi, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_comm s.d i]
    cases s.m.testBit i <;> simp

theorem Stage.bit_apply {s : Stage} {w : Nat} (h : s.ok w = true) (x i : Nat) :
    (s.apply x).testBit i = x.testBit (s.index i) := s.bit_apply_disjoint x i (disjoint h)

theorem Stage.index_twice {s : Stage} {w : Nat} (h : s.ok w = true) (i : Nat) :
    s.index (s.index i) = i := by
  by_cases lo : s.m.testBit i = true
  · have hi : (s.m <<< s.d).testBit (i+s.d) = true := by simp [lo]
    have no : s.m.testBit (i+s.d) = false := Bool.eq_false_of_not_eq_true (fun a => disjoint h ⟨a,hi⟩)
    simp [Stage.index,lo,no,hi]
  · by_cases hi : (s.m <<< s.d).testBit i = true
    · have hh := hi
      simp only [Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq] at hh
      simp only [Stage.index,lo,hi,hh.2,Bool.false_eq_true,↓reduceIte]
      omega
    · simp [Stage.index,lo,hi]

theorem Stage.index_lt {s : Stage} {w i : Nat} (h : s.ok w = true) (hi : i < w) :
    s.index i < w := by
  by_cases lo : s.m.testBit i = true
  · have a : (s.m <<< s.d).testBit (i+s.d) = true := by simp [lo]
    have b : s.m <<< s.d < 2^w := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    simp only [Stage.index,lo,↓reduceIte]
    by_contra! hn
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) hn))
    simp_all
  · unfold Stage.index
    rw [ite_eq_right lo]
    split <;> omega

/-- A routed column always undergoes the same permutation as every other column. -/
theorem route_perm (w : Nat) (st : List Stage) (h : st.all (fun s => s.ok w) = true) :
    ∃ e : Fin w ≃ Fin w, ∀ (x : Nat) (i : Fin w), (route st x).testBit i.val = x.testBit (e i).val := by
  induction st with
  | nil => exact ⟨Equiv.refl _, fun _ _ => rfl⟩
  | cons s rest ih =>
    obtain ⟨hs,hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e,he⟩ := ih hr
    let f := fun i : Fin w => (⟨s.index i.val, s.index_lt hs i.isLt⟩ : Fin w)
    have inv : Function.Involutive f := fun i => Fin.ext (s.index_twice hs i.val)
    refine ⟨e.trans ⟨f,f,inv,inv⟩, ?_⟩
    intro x i
    change (route rest (s.apply x)).testBit i.val = _
    rw [he, s.bit_apply hs]
    rfl

/-- Adjacent equalities on routed rows certify exact lookup, including repeated reads. -/
theorem join_sound (w : Nat) (st : List Stage) (cols : List Nat) (reads : Nat)
    (hs : st.all (fun s => s.ok w) = true)
    (hzero : (route st reads).testBit 0 = false)
    (hc : ∀ c ∈ cols, joined st (route st reads) c = true)
    (i : Fin w) (_hi : reads.testBit i.val = true) :
    ∃ j : Fin w, reads.testBit j.val = false ∧ ∀ c ∈ cols, c.testBit i.val = c.testBit j.val := by
  obtain ⟨e,he⟩ := route_perm w st hs
  let read' := route st reads
  have step (k : Nat) (hk : read'.testBit (k+1) = true) (c : Nat) (hmem : c ∈ cols) :
      (route st c).testBit (k+1) = (route st c).testBit k := by
    have z : read' &&& (route st c ^^^ (route st c <<< 1)) = 0 := eq_of_beq (hc c hmem)
    have hz := congrArg (fun a : Nat => a.testBit (k+1)) z
    simpa [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, hk] using hz
  have origin (k : Nat) : ∃ j ≤ k, read'.testBit j = false ∧
      ∀ c ∈ cols, (route st c).testBit k = (route st c).testBit j := by
    induction k with
    | zero => exact ⟨0,le_rfl,hzero, fun _ _ => rfl⟩
    | succ k ih =>
      cases hbit : read'.testBit (k+1) with
      | false => exact ⟨k+1,le_rfl,hbit,fun _ _ => rfl⟩
      | true =>
        obtain ⟨j,hj,hr,hc'⟩ := ih
        exact ⟨j,by omega,hr,fun c hm => (step k hbit c hm).trans (hc' c hm)⟩
  let k := e.symm i
  obtain ⟨j,hj,hread,hcols⟩ := origin k.val
  let ix : Fin w := ⟨j, lt_of_le_of_lt hj k.isLt⟩
  refine ⟨e ix, ?_, ?_⟩
  · simpa only [← he] using hread
  · intro c hm
    have hh := hcols c hm
    change (route st c).testBit k.val = (route st c).testBit ix.val at hh
    rwa [he, he, show e k = i from e.apply_symm_apply i] at hh

end Wire

namespace Packed
open Wire

private theorem high_off {x w i : Nat} (hx : x < 2^w) (hi : w ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hi))

private theorem repeat_bound {x w : Nat} (hx : x < 2^w) (h : Nat) :
    repeatPow w h x < 2^(w*2^h) := by
  induction h with
  | zero => simpa [repeatPow] using hx
  | succ h ih =>
    let z := w*2^h
    have ks : w <<< h = z := Nat.shiftLeft_eq _ _
    rw [repeatPow, ks, pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    apply Nat.or_lt_two_pow
    · exact ih.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    · change (repeatPow w h x <<< z) < 2^(z+z)
      rw [Nat.shiftLeft_eq, pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

theorem repeat_bit {x w : Nat} (hx : x < 2^w) (h k i : Nat) (hk : k < 2^h) (hi : i < w) :
    (repeatPow w h x).testBit (w*k+i) = x.testBit i := by
  induction h generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [repeatPow,this]
  | succ h ih =>
    have key : w <<< h = w*2^h := Nat.shiftLeft_eq _ _
    rw [repeatPow, Nat.testBit_or, Nat.testBit_shiftLeft, key]
    by_cases small : k < 2^h
    · have hlt : w*k+i < w*2^h := calc
        _ < w*(k+1) := by rw [Nat.mul_succ]; omega
        _ ≤ _ := Nat.mul_le_mul_left _ small
      simp [Nat.not_le_of_gt hlt, ih k small]
    · let k' := k-2^h
      have hle : 2^h ≤ k := by omega
      have kk : k = 2^h+k' := by dsimp [k']; omega
      have hk' : k' < 2^h := by dsimp [k']; rw [pow_succ] at hk; omega
      have he : w*k+i = w*2^h + (w*k'+i) := by
        calc
          w*k+i = w*(2^h+k')+i := congrArg (fun a => w*a+i) kk
          _ = _ := by rw [Nat.mul_add,Nat.add_assoc]
      rw [he,high_off (repeat_bound hx h) (by omega)]
      simp [ih _ hk']

private theorem repeat_shift (w h x d : Nat) :
    (repeatPow w h x) <<< d = repeatPow w h (x <<< d) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [repeatPow, Nat.shiftLeft_or_distrib]
    rw [← ih]
    congr 1
    simp only [← Nat.shiftLeft_add, Nat.add_comm]

private theorem same_stage {s : Stage} {w h k : Nat} (hs : s.ok w = true) (hk : k<2^h)
    (x y : Nat) (agree : ∀ i < w, x.testBit (w*k+i) = y.testBit i) (i : Nat) (hi : i < w) :
    (Stage.apply ⟨s.d,repeatPow w h s.m⟩ x).testBit (w*k+i) = (s.apply y).testBit i := by
  have bound : s.m <<< s.d < 2^w := of_decide_eq_true (Bool.and_eq_true_iff.mp hs).2
  have old : s.m < 2^w := (Nat.le_shiftLeft ..).trans_lt bound
  let s' : Stage := ⟨s.d,repeatPow w h s.m⟩
  have lo : s'.m.testBit (w*k+i) = s.m.testBit i := repeat_bit old h k i hk hi
  have up : (s'.m <<< s'.d).testBit (w*k+i) = (s.m <<< s.d).testBit i := by
    change ((repeatPow w h s.m) <<< s.d).testBit _ = _
    rw [repeat_shift,repeat_bit bound h k i hk hi]
  have sep : ¬ (s'.m.testBit (w*k+i) = true ∧ (s'.m <<< s'.d).testBit (w*k+i) = true) := by
    rw [lo,up]; exact disjoint hs
  change (s'.apply x).testBit _ = _
  rw [s'.bit_apply_disjoint _ _ sep,s.bit_apply hs]
  have idx : s'.index (w*k+i) = w*k+s.index i := by
    simp only [Stage.index,lo,up]
    cases hl : s.m.testBit i
    · cases hu : (s.m <<< s.d).testBit i
      · simp
      · have hd : s.d ≤ i := by
          rw [Nat.testBit_shiftLeft, Bool.and_eq_true_iff] at hu
          exact of_decide_eq_true hu.1
        simp [s']; omega
    · simp [s', Nat.add_assoc]
  rw [idx]; exact agree _ (s.index_lt hs hi)

theorem all_bits {w h k : Nat} (hk : k < 2^h) (st : List Stage) (hs : st.all (fun s => s.ok w) = true)
    (x y : Nat) (agree : ∀ i<w, x.testBit (w*k+i) = y.testBit i) :
    ∀ i<w, (routeAll w h st x).testBit (w*k+i) = (route st y).testBit i := by
  induction st generalizing x y with
  | nil => exact agree
  | cons s tail ih =>
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp hs
    exact ih rest _ _ (same_stage head hk x y agree)

def block (w k x : Nat) := (x >>> (w*k)) % 2^w

theorem block_bit {w i : Nat} (hi : i<w) (k x : Nat) :
    (block w k x).testBit i = x.testBit (w*k+i) := by
  simp [block,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,hi]

theorem joined_block {w h x o : Nat} {st : List Stage} (hs : st.all (fun s => s.ok w) = true)
    (ho : o < 2^w) (hzero : o.testBit 0 = false) (hc : joinedAll w h st o x = true)
    (k : Nat) (hk : k < 2^h) : joined st o (block w k x) = true := by
  have hz : repeatPow w h o &&& (routeAll w h st x ^^^ (routeAll w h st x <<< 1)) = 0 := eq_of_beq hc
  have he := all_bits (w := w) hk st hs x (block w k x) (fun i hi => (block_bit hi k x).symm)
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<w
  · cases i with
    | zero => simp only [Nat.testBit_and, hzero, Bool.false_and, Nat.zero_testBit]
    | succ i =>
      have z := congrArg (fun v : Nat => v.testBit (w*k+(i+1))) hz
      have pred : w*k+(i+1)-1 = w*k+i := by omega
      simpa [Nat.testBit_and, Nat.testBit_xor,Nat.testBit_shiftLeft, repeat_bit ho h k (i+1) hk hi,
        pred, show 1 ≤ w*k+(i+1) by omega, he _ hi, he i (by omega)] using z
  · simp [Nat.testBit_and,high_off ho (by omega : w ≤ i)]

/-- The optimized single-integer check supplies an exact write for every read, in all fields. -/
theorem exactLookup {w h x reads o : Nat} {st : List Stage}
    (hs : st.all (fun s => s.ok w) = true) (flags : route st reads = o)
    (ho : o < 2^w) (hzero : o.testBit 0 = false) (hc : joinedAll w h st o x = true)
    (i : Fin w) (hi : reads.testBit i.val = true) :
    ∃ j : Fin w, reads.testBit j.val = false ∧
      ∀ k < 2^h, x.testBit (w*k+i.val) = x.testBit (w*k+j.val) := by
  let cols := (List.range (2^h)).map (fun k => block w k x)
  have valid (c : Nat) (hm : c ∈ cols) : joined st (route st reads) c = true := by
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
    rw [flags]
    exact joined_block hs ho hzero hc k (List.mem_range.mp hk)
  obtain ⟨j,hj,agree⟩ := join_sound w st cols reads hs (flags ▸ hzero) valid i hi
  refine ⟨j,hj,fun k hk => ?_⟩
  have hh := agree _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)
  simpa only [block_bit i.isLt, block_bit j.isLt] using hh

end Packed

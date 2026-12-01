import Erdos197Density.Rows.ShortCoverWalk.Keys
import Erdos197Density.Rows.ShortCoverWalk.Select

namespace Erdos197Density.Rows.ShortCover.WalkTable
open Walk Leaves

private theorem before_cross {S : Set ℕ} {rank : ℕ → ℕ} {marks : ℕ → Bool} {cut : ℕ}
    (hp : ∀ i ∈ S, marks i = true ↔ rank i < cut) {p : Comparison}
    (h₁ : p.1 ∈ S) (h₂ : p.2 ∈ S) {color : Bool} (a : marks p.1 = color) (b : marks p.2 = !color) :
    Before color rank p.1 p.2 := by
  have lo := hp _ h₁
  have hi := hp _ h₂
  rw [a] at lo; rw [b] at hi
  cases color <;> simp [Before] at * <;> omega

private theorem transport {color : Bool} {rank : ℕ → ℕ} {p q : Comparison}
    (rel : SameComparison rank p q) (h : Before color rank p.1 p.2) : Before color rank q.1 q.2 := by
  cases color
  · exact rel.2.mp h
  · exact rel.1.mp h

private theorem before_trans {color : Bool} {rank : ℕ → ℕ} {a b c : ℕ}
    (h : Before color rank a b) (k : Before color rank b c) : Before color rank a c := by
  cases color <;> simp only [Before,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

private theorem before_irrefl {color : Bool} {rank : ℕ → ℕ} {a : ℕ}
    (h : Before color rank a a) : False := by cases color <;> exact (lt_irrefl _ h)

private theorem cube_bit {t : Inputs} {i p : ℕ} (hp : p<t.len) :
    (((family t).cube i).yes.testBit p = t.cubes.testBit (t.w*(t.k+p)+i)) ∧
    (((family t).cube i).no.testBit p = t.cubes.testBit (t.w*(t.k+t.len+p)+i)) := by
  simp [family,cube,field,readBits_bit,hp]

theorem opposed_false {t : Inputs} (shape : t.shape = true) (paths : t.paths = true)
    {i : ℕ} (hi : i<t.n) (bad : t.cycle.testBit i = true)
    {rank : ℕ → ℕ} (ha : Admissible (MaskPresent t.len t.holes) rank)
    {marks : ℕ → Bool} {cut : ℕ} (hp : ∀ j ∈ MaskPresent t.len t.holes, marks j = true ↔ rank j < cut)
    {color : Bool} (hm : ((family t).cube i).Matches marks color) : False := by
  obtain ⟨_,hw,_,_,_,_⟩ := shape_parts shape
  let s := 2*t.g+i
  let r := (2*t.g+t.n)+i
  obtain ⟨sx,sy,sr⟩ := lookup_valid (i := s) ha paths (by dsimp [s]; omega) (by dsimp [s]; omega)
  obtain ⟨rx,ry,rr⟩ := lookup_valid (i := r) ha paths (by dsimp [r]; omega) (by dsimp [r]; omega)
  have h := (Bool.and_eq_true_iff.mp paths).2
  simp only [opposedOK,Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨roots,ay⟩,an⟩,bn⟩,by_⟩ := h
  have same (j : ℕ) (hj : j<12) :
      t.geom.testBit (t.gw*(12+j)+s) = t.geom.testBit (t.gw*(12+j)+r) := by
    have eq := eq_of_beq (List.all_eq_true.mp roots j (List.mem_range.mpr hj))
    have bits := congrArg (fun z : ℕ => z.testBit i) eq
    simpa [col_bit,bad,hi,Nat.testBit_xor,Nat.add_assoc,s,r] using bits
  have rootEq : geoRoot t s = geoRoot t r := by
    apply Prod.ext
    · apply field_ext; intro p hh; exact same p (by omega)
    · apply field_ext; intro p hh; simpa only [Nat.add_assoc] using same (6+p) (by omega)
  have rel := (rootEq ▸ sr).trans rr.symm
  have mark {start off field_ : ℕ} (v : Wire.sub t.cycle (select (slice t.cubes t.w start t.len)
      t.w t.n t.geom t.gw off field_) = true) (inRange : field t.geom t.gw (off+i) field_ 6 < t.len) :
      t.cubes.testBit (t.w*(start+field t.geom t.gw (off+i) field_ 6)+i) = true := by
    have bit := bit_of_subset v bad
    rw [select_bit (by omega) hi] at bit
    have lim := addr_lt inRange (show i<t.w by omega)
    simpa [slice_bit,lim,Nat.mul_add,Nat.add_assoc] using bit
  have m₁ := hm.1 _ ((cube_bit sx.1).1.trans (mark ay sx.1))
  have m₂ := hm.2 _ ((cube_bit sy.1).2.trans (mark an sy.1))
  have m₃ := hm.2 _ ((cube_bit rx.1).2.trans (mark bn rx.1))
  have m₄ := hm.1 _ ((cube_bit ry.1).1.trans (mark by_ ry.1))
  have fwd := transport rel (before_cross hp sx sy m₁ m₂)
  have rev := before_cross (p := (geoPair t r).swap) hp ry rx m₄ m₃
  exact before_irrefl (before_trans fwd rev)

private theorem edge_before {t : Inputs} (paths : t.paths = true) {row a b : ℕ}
    (he : Boundary.edgeOK t.geom t.gw (2*t.g) t.cubes t.w t.n t.k t.len row a b = true)
    {rank : ℕ → ℕ} (ha : Admissible (MaskPresent t.len t.holes) rank)
    {marks : ℕ → Bool} {cut : ℕ} (hp : ∀ j ∈ MaskPresent t.len t.holes, marks j = true ↔ rank j < cut)
    {color : Bool} (hm : ((family t).cube row).Matches marks color) :
    Before color rank (geoPair t b).1 (geoPair t b).2 := by
  simp only [Boundary.edgeOK,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at he
  obtain ⟨⟨⟨⟨⟨ai,bi⟩,_⟩,roots⟩,yes⟩,no⟩ := he
  obtain ⟨sx,sy,sr⟩ := source_valid ha paths ai
  obtain ⟨_,_,rr⟩ := source_valid ha paths bi
  change geoRoot t a = geoRoot t b at roots
  apply transport ((roots ▸ sr).trans rr.symm)
  exact before_cross hp sx sy (hm.1 _ ((cube_bit sx.1).1.trans yes)) (hm.2 _ ((cube_bit sy.1).2.trans no))

theorem long_false {t : Inputs} (paths : t.paths = true) {i : ℕ} (bad : t.long.testBit i = true)
    (hc : Boundary.longOK t.geom t.gw (2*t.g) t.cubes t.w t.n t.k t.len t.long t.longs = true)
    {rank : ℕ → ℕ} (ha : Admissible (MaskPresent t.len t.holes) rank)
    {marks : ℕ → Bool} {cut : ℕ} (hp : ∀ j ∈ MaskPresent t.len t.holes, marks j = true ↔ rank j < cut)
    {color : Bool} (hm : ((family t).cube i).Matches marks color) : False := by
  obtain ⟨mask,all⟩ := Bool.and_eq_true_iff.mp hc
  have eq := eq_of_beq mask
  simp only [Nat.shiftLeft_eq,Nat.one_mul] at eq
  rw [← eq] at bad
  obtain ⟨⟨j,arcs⟩,mem,idx⟩ := ((Trace.fold_bits Prod.fst t.longs 0 i).mp bad).resolve_left (by simp)
  change j=i at idx
  subst j
  have valid := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all (i,arcs) mem)).2
  let run := Boundary.cycleFrom t.geom t.gw (2*t.g) t.cubes t.w t.n t.k t.len i
  have close (start cursor : ℕ) (xs : List (ℕ × ℕ)) (prev : Before color rank start cursor)
      (check : run start cursor xs = true) : False := by
    induction xs generalizing cursor with
    | nil =>
      exact before_irrefl ((show cursor=start from eq_of_beq check) ▸ prev)
    | cons arc rest ih =>
      obtain ⟨⟨at_,edge⟩,tail⟩ := (Bool.and_eq_true_iff.mp check).imp_left Bool.and_eq_true_iff.mp
      have cur : cursor = (geoPair t arc.2).1 := eq_of_beq at_
      exact ih _ (before_trans (cur ▸ prev) (edge_before paths edge ha hp hm)) tail
  cases arcs with
  | nil => simp [Boundary.cycleOK] at valid
  | cons arc rest =>
    obtain ⟨⟨_,edge⟩,tail⟩ := (Bool.and_eq_true_iff.mp valid).imp_left Bool.and_eq_true_iff.mp
    exact close _ _ rest (edge_before paths edge ha hp hm) tail

end Erdos197Density.Rows.ShortCover.WalkTable

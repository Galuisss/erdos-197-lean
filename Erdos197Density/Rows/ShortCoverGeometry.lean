import Erdos197Density.Rows.ShortCoverScore
import Erdos197Density.Rows.ShortForest

/-! Guarded comparison paths and finite strict-rank cycles. -/

namespace Erdos197Density.Rows.ShortCover

def subsetBits (small big : ℕ) : Bool := (small &&& big) == small

theorem bit_of_subset {a b i : ℕ} (h : subsetBits a b = true) (hi : a.testBit i = true) :
    b.testBit i = true := by
  have eq : a &&& b = a := eq_of_beq h
  have he := congrArg (fun x : ℕ => x.testBit i) eq
  simpa [Nat.testBit_and, hi] using he

structure Path where
  pair : Comparison
  root : Comparison
  guard : ℕ

structure Reflection where
  a : ℕ
  b : ℕ
  d : ℕ
  i : ℕ
  flip : Bool

def Reflection.base (r : Reflection) := flipComparison r.flip (r.a, r.a + r.b*r.d)
def Reflection.point (r : Reflection) := flipComparison r.flip (r.a+2*r.i*r.d, r.a+r.b*r.d)

def Reflection.check (r : Reflection) (guard : ℕ) : Bool :=
  decide (Odd r.b ∧ 0 < r.d ∧ r.i ≤ r.b) && guard.testBit (r.a+r.b*r.d) &&
    (List.range (r.b+1)).all (fun k => guard.testBit (r.a+2*k*r.d))

def GuardOn (S : Set ℕ) (guard : ℕ) : Prop := ∀ i, guard.testBit i = true → i ∈ S

theorem Reflection.sound {r : Reflection} {guard : ℕ} {S : Set ℕ} {rank : ℕ → ℕ}
    (ha : Admissible S rank) (hg : GuardOn S guard) (h : r.check guard = true) :
    SameComparison rank r.point r.base := by
  simp only [Reflection.check, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hd,hi⟩,hc⟩,hs⟩ := h
  exact (sameComparison_reflection ha r.a r.b r.d r.i hb hd (hg _ hc)
    (fun k hk => hg _ (List.all_eq_true.mp hs _ (List.mem_range.mpr (by omega)))) hi).flip _

inductive PathRule
  | root
  | link (parent : ℕ) (reflection : Reflection)

structure Geometry where
  size : ℕ
  path : ℕ → Path
  rule : ℕ → PathRule

def Geometry.check (g : Geometry) (i : ℕ) : Bool :=
  let p := g.path i
  p.guard.testBit p.pair.1 && p.guard.testBit p.pair.2 &&
  match g.rule i with
  | .root => p.pair == p.root
  | .link j r =>
    let prev := g.path j
    decide (j < i ∧ p.root = prev.root) && subsetBits prev.guard p.guard &&
      r.check p.guard &&
      decide ((p.pair = r.point ∧ prev.pair = r.base) ∨ (p.pair = r.base ∧ prev.pair = r.point))

theorem Geometry.sound (g : Geometry) (checks : ∀ i, i < g.size → g.check i = true)
    {S : Set ℕ} {rank : ℕ → ℕ} (ha : Admissible S rank) (i : ℕ) (hi : i < g.size)
    (hg : GuardOn S (g.path i).guard) :
    (g.path i).pair.1 ∈ S ∧ (g.path i).pair.2 ∈ S ∧
      SameComparison rank (g.path i).pair (g.path i).root := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hc := checks i hi
    simp only [Geometry.check, Bool.and_eq_true_iff] at hc
    rcases hc with ⟨⟨h₁,h₂⟩,hr⟩
    refine ⟨hg _ h₁, hg _ h₂, ?_⟩
    cases eq : g.rule i with
    | root =>
      simp only [eq, beq_iff_eq] at hr
      rw [hr]
      exact SameComparison.refl _ _
    | link j r =>
      simp only [eq, Bool.and_eq_true_iff, decide_eq_true_eq] at hr
      obtain ⟨⟨⟨⟨hj,he⟩,hs⟩,hc⟩,hp⟩ := hr
      have prev := (ih j hj (hj.trans hi) (fun x hx => hg _ (bit_of_subset hs hx))).2.2
      have step := r.sound ha hg hc
      rw [he]
      apply SameComparison.trans _ prev
      rcases hp with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · simpa only [h1,h2] using step
      · simpa only [h1,h2] using step.symm

structure Arc where
  source : ℕ
  target : ℕ
  flip : Bool

def Arc.edge (arc : Arc) (g : Geometry) := flipComparison arc.flip (g.path arc.target).pair

def available (n holes support : ℕ) : Bool := support < 2^n && (support &&& holes) == 0

theorem available_guard {n holes support : ℕ} (h : available n holes support = true) :
    GuardOn (MaskPresent n holes) support := by
  obtain ⟨hbound, hempty⟩ := Bool.and_eq_true_iff.mp h
  have hlt : support < 2^n := of_decide_eq_true hbound
  have hz : support &&& holes = 0 := eq_of_beq hempty
  intro i hi
  refine ⟨?_, ?_⟩
  · by_contra! he
    have hh := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) he))
    simp_all
  · have he := congrArg (fun x : ℕ => x.testBit i) hz
    simpa [Nat.testBit_and, hi] using he

def Arc.check (arc : Arc) (g : Geometry) (n holes : ℕ) (c : Cube) : Bool :=
  let a := g.path arc.source
  let b := g.path arc.target
  let p := flipComparison arc.flip a.pair
  decide (arc.source < g.size ∧ arc.target < g.size ∧ a.root = b.root) &&
    available n holes a.guard && available n holes b.guard &&
    c.yes.testBit p.1 && c.no.testBit p.2

def Before (color : Bool) (rank : ℕ → ℕ) (x y : ℕ) : Prop :=
  if color then rank x < rank y else rank y < rank x

theorem Arc.sound {g : Geometry} (checks : ∀ i, i < g.size → g.check i = true)
    {n holes : ℕ} {rank : ℕ → ℕ} (ha : Admissible (MaskPresent n holes) rank)
    {marks : ℕ → Bool} {cut : ℕ} (hp : ∀ i ∈ MaskPresent n holes, marks i = true ↔ rank i < cut)
    {c : Cube} {color : Bool} (hm : c.Matches marks color) {a : Arc}
    (hc : a.check g n holes c = true) :
    Before color rank (a.edge g).1 (a.edge g).2 := by
  simp only [Arc.check, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨ia,ib,he⟩,hga⟩,hgb⟩,hy⟩,hn⟩ := hc
  obtain ⟨h₁,h₂,hs⟩ := g.sound checks ha _ ia (available_guard hga)
  have ht := (g.sound checks ha _ ib (available_guard hgb)).2.2
  rw [he] at hs
  have comp := (hs.trans ht.symm).flip a.flip
  let p := flipComparison a.flip (g.path a.source).pair
  have hpositions : p.1 ∈ MaskPresent n holes ∧ p.2 ∈ MaskPresent n holes := by
    cases hf : a.flip <;> simp [p, flipComparison, hf, h₁, h₂]
  have hy' := (hp _ hpositions.1)
  have hn' := (hp _ hpositions.2)
  have m1 : marks p.1 = color := hm.1 _ hy
  have m2 : marks p.2 = !color := hm.2 _ hn
  rw [m1] at hy'
  rw [m2] at hn'
  change SameComparison rank p (a.edge g) at comp
  cases color <;> simp [Before] at *
  · exact comp.2.mp (by omega)
  · exact comp.1.mp (by omega)

def cycleFrom (g : Geometry) (n holes : ℕ) (c : Cube) (start : ℕ) : ℕ → List Arc → Bool
  | current, [] => current == start
  | current, a :: rest =>
    (a.edge g).1 == current && a.check g n holes c &&
      cycleFrom g n holes c start (a.edge g).2 rest

theorem cycle_false {g : Geometry} (checks : ∀ i, i < g.size → g.check i = true)
    {n holes : ℕ} {rank : ℕ → ℕ} (ha : Admissible (MaskPresent n holes) rank)
    {marks : ℕ → Bool} {cut : ℕ} (hp : ∀ i ∈ MaskPresent n holes, marks i = true ↔ rank i < cut)
    {c : Cube} {color : Bool} (hm : c.Matches marks color) {a : Arc} {arcs : List Arc}
    (hc : cycleFrom g n holes c (a.edge g).1 (a.edge g).1 (a::arcs) = true) : False := by
  have run (start current : ℕ) (tail : List Arc) (hbefore : Before color rank start current)
      (h : cycleFrom g n holes c start current tail = true) : False := by
    induction tail generalizing current with
    | nil =>
      have he : current = start := eq_of_beq h
      cases color <;> simp_all [Before]
    | cons b rest ih =>
      obtain ⟨⟨hx, hb⟩,ht⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
      have he : (b.edge g).1 = current := eq_of_beq hx
      have step := b.sound checks ha hp hm hb
      rw [he] at step
      apply ih _ _ ht
      cases color <;> simp [Before] at * <;> omega
  simp only [cycleFrom, beq_self_eq_true, Bool.true_and, Bool.and_eq_true_iff] at hc
  exact run _ _ arcs (a.sound checks ha hp hm hc.1) hc.2

end Erdos197Density.Rows.ShortCover

import Erdos197Density.Rows.ShortCoverGeometry
import Erdos197Density.Rows.ShortFixedProductionSupport

/-! Exhaustive decision DAGs for short-row score bounds. -/

namespace Erdos197Density.Rows.ShortCover

def Cube.sub (small big : Cube) := subsetBits small.yes big.yes && subsetBits small.no big.no

theorem Cube.matches_sub {a b : Cube} {marks : ℕ → Bool} {color : Bool}
    (hab : a.sub b = true) (hm : b.Matches marks color) : a.Matches marks color := by
  obtain ⟨hy,hn⟩ := Bool.and_eq_true_iff.mp hab
  exact ⟨fun i h => hm.1 _ (bit_of_subset hy h), fun i h => hm.2 _ (bit_of_subset hn h)⟩

def Cube.assign (c : Cube) (i : ℕ) (value : Bool) : Cube :=
  if value then ⟨c.yes ||| 2^i, c.no⟩ else ⟨c.yes, c.no ||| 2^i⟩

theorem Cube.matches_assign {c : Cube} {marks : ℕ → Bool} {color : Bool}
    (hm : c.Matches marks color) (i : ℕ) :
    (c.assign i (marks i == color)).Matches marks color := by
  by_cases h : marks i = color
  · simp only [h, beq_self_eq_true, Cube.assign, ↓reduceIte]
    refine ⟨?_, hm.2⟩
    intro j hj
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hj
    rcases hj with hj | rfl
    · exact hm.1 _ hj
    · exact h
  · have eqb : (marks i == color) = false := by simp [h]
    simp only [eqb, Cube.assign, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hm.1, ?_⟩
    intro j hj
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hj
    rcases hj with hj | rfl
    · exact hm.2 _ hj
    · cases color <;> cases hi : marks i <;> simp_all

inductive Rule
  | score
  | cycle (first : Arc) (rest : List Arc)
  | split (position yesChild noChild : ℕ)

structure Table where
  size : ℕ
  cube : ℕ → Cube
  rule : ℕ → Rule

structure Target where
  kind : ScoreKind
  length : ℕ
  gap : ℕ
  upper : ℕ

def Table.check (t : Table) (g : Geometry) (b : Target) (holes i : ℕ) : Bool :=
  let c := t.cube i
  match t.rule i with
  | .score => scoreUpper b.kind b.length b.gap holes c ≤ b.upper
  | .cycle a rest => cycleFrom g b.length holes c (a.edge g).1 (a.edge g).1 (a::rest)
  | .split x l r => decide (l < i ∧ r < i) &&
      (t.cube l).sub (c.assign x true) && (t.cube r).sub (c.assign x false)

theorem Table.sound {t : Table} {g : Geometry} {b : Target} {holes : ℕ}
    (geom : ∀ j, j < g.size → g.check j = true)
    (checks : ∀ i, i < t.size → t.check g b holes i = true)
    {rank : ℕ → ℕ} (ha : Admissible (MaskPresent b.length holes) rank)
    {marks : ℕ → Bool} {cut : ℕ}
    (hp : ∀ i ∈ MaskPresent b.length holes, marks i = true ↔ rank i < cut)
    (i : ℕ) (hi : i < t.size) {color : Bool} (hm : (t.cube i).Matches marks color) :
    indexIntegerScore b.kind (shortMaskRow holes marks) b.length b.gap ≤ b.upper := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hc := checks i hi
    cases eq : t.rule i with
    | score =>
      simp only [Table.check, eq, decide_eq_true_eq] at hc
      exact (scoreUpper_sound hm _ _ _ _).trans hc
    | cycle a rest =>
      simp only [Table.check, eq] at hc
      exact False.elim (cycle_false geom ha hp hm hc)
    | split x l r =>
      simp only [Table.check, eq, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hl,hr⟩,hyl⟩,hnr⟩ := hc
      have hh := Cube.matches_assign hm x
      cases hv : (marks x == color) with
      | true =>
        rw [hv] at hh
        exact ih l hl (hl.trans hi) (Cube.matches_sub hyl hh)
      | false =>
        rw [hv] at hh
        exact ih r hr (hr.trans hi) (Cube.matches_sub hnr hh)

structure CubeFamily where
  size : ℕ
  cube : ℕ → Cube

def Table.family (t : Table) : CubeFamily := ⟨t.size,t.cube⟩

/-- A certified matching cube bounds the score of every realizing prefix. -/
def CubeFamily.Bounds (t : CubeFamily) (b : Target) (holes : ℕ) : Prop :=
  ∀ {rank : ℕ → ℕ}, Admissible (MaskPresent b.length holes) rank →
  ∀ {marks : ℕ → Bool} {cut : ℕ},
    (∀ i ∈ MaskPresent b.length holes, marks i = true ↔ rank i < cut) →
    ∀ i, i < t.size → ∀ {color}, (t.cube i).Matches marks color →
      indexIntegerScore b.kind (shortMaskRow holes marks) b.length b.gap ≤ b.upper

/-- One pivot can be given the reference color, since both color polarities are sound. -/
theorem CubeFamily.fixedOfBounds {t : CubeFamily} {b : Target} {holes root pivot : ℕ}
    (sound : t.Bounds b holes)
    (hr : root < t.size) (hstart : (t.cube root).sub ⟨2^pivot, 0⟩ = true) :
    ShortFixedSemanticBound b.kind b.length b.gap b.upper holes := by
  intro marks rank cut ha hp
  have hm : Cube.Matches ⟨2^pivot, 0⟩ marks (marks pivot) := by
    constructor
    · intro i h
      have he : pivot = i := by simpa [Nat.testBit_two_pow] using h
      rw [he]
    · intro i h
      simp at h
  exact sound ha (fun i h => hp ⟨i, h.1⟩ h.2) root hr (Cube.matches_sub hstart hm)

theorem Table.fixed {t : Table} {g : Geometry} {b : Target} {holes root pivot : ℕ}
    (geom : ∀ j, j < g.size → g.check j = true)
    (checks : ∀ i, i < t.size → t.check g b holes i = true)
    (hr : root < t.size) (hstart : (t.cube root).sub ⟨2^pivot, 0⟩ = true) :
    ShortFixedSemanticBound b.kind b.length b.gap b.upper holes :=
  CubeFamily.fixedOfBounds (t := t.family) (by intro rank ha marks cut hp i hi color hm; exact t.sound geom checks ha hp i hi hm) hr hstart

/-- Half-open checking ranges compose without unfolding the block proofs. -/
def Checked (f : ℕ → Bool) (lo hi : ℕ) := ∀ i, lo ≤ i → i < hi → f i = true

theorem Checked.of_all (f : ℕ → Bool) (lo count : ℕ)
    (h : (List.range count).all (fun j => f (lo+j)) = true) : Checked f lo (lo+count) := by
  intro i h₁ h₂
  have hh := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le h₁] at hh

theorem Checked.join {f : ℕ → Bool} {lo mid hi : ℕ}
    (a : Checked f lo mid) (b : Checked f mid hi) : Checked f lo hi := by
  intro i h₁ h₂
  by_cases h : i < mid
  · exact a _ h₁ h
  · exact b _ (by omega) h₂

end Erdos197Density.Rows.ShortCover

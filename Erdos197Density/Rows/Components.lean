import Erdos197Density.Rows.Recurrence
import Erdos197Density.Interior

/-! Soundness of comparison components and their forced directions. -/

namespace Erdos197Density.Rows

abbrev Comparison := ℕ × ℕ

/-- Two comparisons have the same direction in the realizing order. -/
def SameComparison (rank : ℕ → ℕ) (p q : Comparison) : Prop :=
  (rank p.1 < rank p.2 ↔ rank q.1 < rank q.2) ∧
    (rank p.2 < rank p.1 ↔ rank q.2 < rank q.1)

theorem SameComparison.refl (rank : ℕ → ℕ) (p : Comparison) : SameComparison rank p p :=
  ⟨Iff.rfl, Iff.rfl⟩

theorem SameComparison.symm {rank : ℕ → ℕ} {p q : Comparison}
    (h : SameComparison rank p q) : SameComparison rank q p :=
  ⟨h.1.symm, h.2.symm⟩

theorem SameComparison.trans {rank : ℕ → ℕ} {p q r : Comparison}
    (h : SameComparison rank p q) (h' : SameComparison rank q r) : SameComparison rank p r :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- Primitive odd-reflection links are sound, also when the surrounding row has holes. -/
theorem sameComparison_reflection {S : Set ℕ} {rank : ℕ → ℕ}
    (ha : Admissible S rank) (a b d i : ℕ) (hb : Odd b) (hd : 0 < d)
    (hc : a + b * d ∈ S) (hrow : ∀ k, k ≤ b → a + 2 * k * d ∈ S) (hi : i ≤ b) :
    SameComparison rank (a + 2 * i * d, a + b * d) (a, a + b * d) := by
  have hforward := odd_reflection_comparison ha a b d hb hd hc hrow i hi
  have hodd := Nat.odd_iff.mp hb
  have hne₀ : rank (a + 2 * i * d) ≠ rank (a + b * d) := by
    intro he
    have := ha.inj (hrow i hi) hc he
    have hbi : 2 * i = b := by nlinarith
    omega
  have hne₁ : rank a ≠ rank (a + b * d) := by
    intro he
    have := ha.inj (by simpa using hrow 0 (by omega)) hc he
    have hbpos : 0 < b := by omega
    nlinarith
  exact ⟨hforward, by dsimp; omega⟩

def ComponentSound (rank : ℕ → ℕ) (links : Comparison → Comparison → Prop) : Prop :=
  ∀ p q, links p q → SameComparison rank p q

/-- Union of primitive comparison components preserves their common direction. -/
theorem componentClosure_sound {rank : ℕ → ℕ} {links : Comparison → Comparison → Prop}
    (hs : ComponentSound rank links) : ComponentSound rank (Relation.EqvGen links) := by
  intro p q hpq
  induction hpq with
  | rel p q h => exact hs p q h
  | refl p => exact SameComparison.refl rank p
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def CrossesCut {n : ℕ} (w : Row n) (p : Comparison) : Prop :=
  extend w p.1 = some true ∧ extend w p.2 = some false

theorem prefix_extend {n : ℕ} {w : Row n} {rank : ℕ → ℕ} {cut : ℕ}
    (hp : IsPrefix w rank cut) (i : ℕ) (b : Bool) (hb : extend w i = some b) :
    b = true ↔ rank i < cut := by
  by_cases hi : i < n
  · exact hp ⟨i, hi⟩ b (by simpa [extend, hi] using hb)
  · simp [extend, hi] at hb

theorem crossesCut_lt {n : ℕ} {w : Row n} {rank : ℕ → ℕ} {cut : ℕ}
    (hp : IsPrefix w rank cut) {p : Comparison} (h : CrossesCut w p) :
    rank p.1 < rank p.2 := by
  have h₁ := prefix_extend hp p.1 true h.1
  have h₂ := prefix_extend hp p.2 false h.2
  simp only [Bool.false_eq_true, false_iff, true_iff] at h₁ h₂
  omega

/-- The checker orients a component only when a pair crosses the prefix cut. -/
def ForcedEdge {n : ℕ} (w : Row n) (components : Comparison → Comparison → Prop)
    (x y : ℕ) : Prop :=
  CrossesCut w (x, y) ∨
    (∃ p, components p (x, y) ∧ CrossesCut w p) ∨
    (∃ p, components p (y, x) ∧ CrossesCut w (p.2, p.1))

theorem forcedEdge_lt {n : ℕ} {w : Row n} {rank : ℕ → ℕ} {cut : ℕ}
    {components : Comparison → Comparison → Prop}
    (hp : IsPrefix w rank cut) (hs : ComponentSound rank components)
    {x y : ℕ} (he : ForcedEdge w components x y) : rank x < rank y := by
  rcases he with h | ⟨p, hr, hc⟩ | ⟨p, hr, hc⟩
  · exact crossesCut_lt hp h
  · exact (hs p (x, y) hr).1.mp (crossesCut_lt hp hc)
  · exact (hs p (y, x) hr).2.mp (crossesCut_lt hp hc)

/-- A true prefix passes the forced-comparison acyclicity test. -/
theorem forcedEdges_acyclic {n : ℕ} {w : Row n} {rank : ℕ → ℕ} {cut : ℕ}
    {components : Comparison → Comparison → Prop}
    (hp : IsPrefix w rank cut) (hs : ComponentSound rank components) :
    ∀ x, ¬ Relation.TransGen (ForcedEdge w components) x x := by
  have hpath : ∀ x y, Relation.TransGen (ForcedEdge w components) x y → rank x < rank y := by
    intro x y hxy
    induction hxy with
    | single he => exact forcedEdge_lt hp hs he
    | tail _ he ih => exact ih.trans (forcedEdge_lt hp hs he)
  intro x hxx
  exact (lt_irrefl (rank x)) (hpath x x hxx)

end Erdos197Density.Rows

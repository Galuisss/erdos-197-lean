import Erdos197Density.Rows.Generator

/-! Cached parity requirements for the complete-row extension test. -/

namespace Erdos197Density.Rows

structure OrientationFlags where
  evenFirst : Bool
  oddFirst : Bool
  deriving DecidableEq

def OrientationFlags.merge (a b : OrientationFlags) : OrientationFlags :=
  ⟨a.evenFirst || b.evenFirst, a.oddFirst || b.oddFirst⟩

def OrientationFlags.swap (a : OrientationFlags) : OrientationFlags :=
  ⟨a.oddFirst, a.evenFirst⟩

def OrientationFlags.accepts (a : OrientationFlags) : Bool := !(a.evenFirst && a.oddFirst)

def OrientationFlags.Compatible (a : OrientationFlags) (orientation : Bool) : Prop :=
  (a.evenFirst = true → orientation = true) ∧ (a.oddFirst = true → orientation = false)

theorem OrientationFlags.merge_compatible {a b : OrientationFlags} {orientation : Bool}
    (ha : a.Compatible orientation) (hb : b.Compatible orientation) :
    (a.merge b).Compatible orientation := by
  rcases a with ⟨ae, ao⟩
  rcases b with ⟨be, bo⟩
  cases ae <;> cases ao <;> cases be <;> cases bo <;> cases orientation <;>
    simp_all [Compatible, merge]

theorem OrientationFlags.swap_compatible {a : OrientationFlags} {orientation : Bool}
    (ha : a.Compatible (!orientation)) : a.swap.Compatible orientation := by
  rcases a with ⟨ae, ao⟩
  cases ae <;> cases ao <;> cases orientation <;> simp_all [Compatible, swap]

theorem OrientationFlags.accepts_of_compatible {a : OrientationFlags} {orientation : Bool}
    (ha : a.Compatible orientation) : a.accepts = true := by
  rcases a with ⟨ae, ao⟩
  cases ae <;> cases ao <;> cases orientation <;> simp_all [Compatible, accepts]

/-- The only reflected triple newly exposed by extending both ends. -/
def endFlags (length word : ℕ) : OrientationFlags :=
  if length % 4 = 3 ∧
      (word.testBit 0 ≠ word.testBit (length / 2) ∨
        word.testBit (length - 1) ≠ word.testBit (length / 2)) then
    if word.testBit (length / 2) then ⟨false, true⟩ else ⟨true, false⟩
  else ⟨false, false⟩

theorem endFlags_compatible {length word : ℕ} {rank : ℕ → ℕ} {cut : ℕ}
    (ha : Admissible (Set.Iio length) rank)
    (hp : ∀ i, i < length → (word.testBit i = true ↔ rank i < cut)) :
    (endFlags length word).Compatible (decide (rank 0 < rank 1)) := by
  by_cases hpattern : length % 4 = 3 ∧
      (word.testBit 0 ≠ word.testBit (length / 2) ∨
        word.testBit (length - 1) ≠ word.testBit (length / 2))
  · rw [endFlags, ite_eq_left hpattern]
    have hmod := hpattern.1
    have hlength : 3 ≤ length := by omega
    have hmiddle : length / 2 < length := by omega
    have hlast : length - 1 < length := by omega
    have hodd : Odd (length / 2) := Nat.odd_iff.mpr (by omega)
    have hlastEq : length - 1 = 2 * (length / 2) := by omega
    have hfull : Set.Icc 0 (length - 1) ⊆ Set.Iio length := by
      intro i hi
      exact Set.mem_Iio.mpr (by have := hi.2; omega)
    have hleft := (reflected_pair_orientation ha hfull
      (p := 0) (q := length / 2) (by omega) (by omega)
      (by simpa using hodd) (Or.inr (by omega))).1 (by simp : Even (0 : ℕ))
    have hright := (reflected_pair_orientation ha hfull
      (p := length / 2) (q := length - 1) (by omega) (by omega)
      (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hodd; omega))
      (Or.inl (by omega))).2 hodd
    have hp₀ := hp 0 (by omega)
    have hp₁ := hp (length / 2) hmiddle
    have hp₂ := hp (length - 1) hlast
    by_cases hdir : rank 0 < rank 1 <;>
      cases hzero : word.testBit 0 <;> cases hmid : word.testBit (length / 2) <;>
      cases hlast : word.testBit (length - 1) <;>
      simp_all [OrientationFlags.Compatible] <;> omega
  · rw [endFlags, ite_eq_right hpattern]
    simp [OrientationFlags.Compatible]

def nextFlags (high low : OrientationFlags) (length word : ℕ) : OrientationFlags :=
  (high.swap.merge low).merge (endFlags length word)

theorem nextFlags_compatible {length word : ℕ} {rank : ℕ → ℕ} {cut : ℕ}
    {high low : OrientationFlags}
    (ha : Admissible (Set.Iio length) rank)
    (hp : ∀ i, i < length → (word.testBit i = true ↔ rank i < cut))
    (hhigh : high.Compatible (!decide (rank 0 < rank 1)))
    (hlow : low.Compatible (decide (rank 0 < rank 1))) :
    (nextFlags high low length word).accepts = true := by
  apply OrientationFlags.accepts_of_compatible (orientation := decide (rank 0 < rank 1))
  exact OrientationFlags.merge_compatible
    (OrientationFlags.merge_compatible (OrientationFlags.swap_compatible hhigh) hlow)
    (endFlags_compatible ha hp)

end Erdos197Density.Rows

import Mathlib

/-! Shared definitions for the density results of Erdős problem 197. -/

namespace Erdos197Density

open Filter
open scoped Topology

/-- The paper's ambient positive integers. -/
def Positives : Set ℕ := Set.Ici 1

/-- Complement relative to the positive integers. -/
def positiveComplement (S : Set ℕ) : Set ℕ := Positives \ S

/-- A natural-valued rank with the midpoint extremum property. -/
structure Admissible (S : Set ℕ) (rank : ℕ → ℕ) : Prop where
  inj : Set.InjOn rank S
  mid : ∀ x y z, x ∈ S → y ∈ S → z ∈ S → x < y → x + z = 2 * y →
    (rank y < rank x ↔ rank y < rank z)

/-- Every element has a finite position in an admissible order. -/
def Permutable (S : Set ℕ) : Prop :=
  S ⊆ Positives ∧ ∃ rank : ℕ → ℕ, Admissible S rank

/-- A listing avoids arithmetic progressions in either numerical direction. -/
def AvoidsMonotoneAP {ι : Type*} [LT ι] (f : ι → ℕ) : Prop :=
  ∀ i j k, i < j → j < k →
    ¬ ((f i < f j ∧ f j < f k ∧ f i + f k = 2 * f j) ∨
       (f k < f j ∧ f j < f i ∧ f i + f k = 2 * f j))

/-- Elements occurring strictly before a given rank cut. -/
def rankPrefix (S : Set ℕ) (rank : ℕ → ℕ) (cut : ℕ) : Set ℕ :=
  {n ∈ S | rank n < cut}

noncomputable section
open Classical

/-- Closed interval counts, always restricted to positive integers. -/
def intervalCount (S : Set ℕ) (a b : ℕ) : ℕ :=
  ((Finset.Icc (max 1 a) b).filter (· ∈ S)).card

def count (S : Set ℕ) (X : ℕ) : ℕ := intervalCount S 1 X

def missingCount (S : Set ℕ) (a b : ℕ) : ℕ :=
  intervalCount (positiveComplement S) a b

def residueCount (S : Set ℕ) (X d a : ℕ) : ℕ :=
  count {n ∈ S | n % d = a % d} X

def densityRatio (S : Set ℕ) (X : ℕ) : ℝ := (count S X : ℝ) / X

def upperDensity (S : Set ℕ) : ℝ := limsup (densityRatio S) atTop

def lowerDensity (S : Set ℕ) : ℝ := liminf (densityRatio S) atTop

def alpha : ℝ := sSup {d | ∃ S, Permutable S ∧ upperDensity S = d}

def beta : ℝ := sSup {d | ∃ S, Permutable S ∧ lowerDensity S = d}

/-- Three disjoint sets covering exactly the positive integers. -/
structure PositivePartition (R B E : Set ℕ) : Prop where
  cover : R ∪ B ∪ E = Positives
  red_blue : Disjoint R B
  red_exceptional : Disjoint R E
  blue_exceptional : Disjoint B E

def HalfCountEstimate (S : Set ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
    |(count S X : ℝ) - (X : ℝ) / 2| ≤ C * ((X : ℝ) / Real.log X)

def SparseCountEstimate (S : Set ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
    (count S X : ℝ) ≤ C * ((X : ℝ) / Real.log X)

/-- A uniform constant over all odd moduli and residue classes. -/
def OddResidueEstimate (S : Set ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X d a : ℕ, 2 ≤ X → Odd d →
    |(residueCount S X d a : ℝ) - (X : ℝ) / (2 * d)| ≤
      C * ((X : ℝ) / (d * Real.log X) + (Real.log X) ^ 2)

end
end Erdos197Density

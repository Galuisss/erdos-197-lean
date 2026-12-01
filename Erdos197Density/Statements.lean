import Erdos197Density.Basic

/-! Public targets, with the paper's quantifiers and closed interval conventions. -/

namespace Erdos197Density

open Filter

def ConstructionStatement : Prop :=
  ∃ R B E : Set ℕ, PositivePartition R B E ∧
    Permutable R ∧ Permutable B ∧ Permutable E ∧
    HalfCountEstimate R ∧ HalfCountEstimate B ∧ SparseCountEstimate E ∧
    OddResidueEstimate R ∧ OddResidueEstimate B

def WindowStatement : Prop :=
  ∀ ratio : ℝ, 2 < ratio → ∃ δ : ℝ, 0 < δ ∧
    ∀ S : Set ℕ, Permutable S → ∀ᶠ N : ℕ in atTop,
      δ * N ≤ (missingCount S N ⌊ratio * N⌋₊ : ℝ)

def ExplicitWindowStatement : Prop :=
  ∀ S : Set ℕ, Permutable S → ∀ᶠ N : ℕ in atTop,
    (N : ℝ) / 33 ≤ (missingCount S N (3 * N) : ℝ) ∧
    3 * (N : ℝ) / 43 ≤ (missingCount S N (4 * N) : ℝ)

def DoublingSharpnessStatement : Prop :=
  ∀ h : ℕ → ℝ, Tendsto h atTop atTop →
    ∃ S : Set ℕ, Permutable S ∧
      ∃ᶠ N : ℕ in atTop, (missingCount S N (2 * N) : ℝ) < h N

noncomputable def doublingScale (c : ℝ) (k : ℕ) : ℕ := ⌊c * 2 ^ k⌋₊

def DoublingDensityStatement : Prop :=
  ∀ S : Set ℕ, Permutable S → ∀ c : ℝ, 0 < c →
    ∃ᶠ k : ℕ in atTop,
      let X := doublingScale c k
      (X : ℝ) / 18 < (missingCount S 1 X : ℝ)

def DensityStatement : Prop :=
  (2 / 3 : ℝ) ≤ alpha ∧ alpha ≤ 39 / 41 ∧
  (1 / 2 : ℝ) ≤ beta ∧ beta ≤ 17 / 18 ∧ DoublingDensityStatement

/-- The same constant works for both principal sets and all allowed classes. -/
def RelativeOddResidueEstimate (R B : Set ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X d a : ℕ, 2 ≤ X → Odd d →
    (d : ℝ) ≤ (X : ℝ) / (Real.log X) ^ 3 →
    ∀ S ∈ ({R, B} : Set (Set ℕ)),
      |(residueCount S X d a : ℝ) / ((X : ℝ) / (2 * d)) - 1| ≤
        C / Real.log X

end Erdos197Density

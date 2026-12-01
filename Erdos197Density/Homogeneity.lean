import Erdos197Density.Basic

/-! Local translation invariance of limiting window profiles. -/

namespace Erdos197Density

open MeasureTheory

def LocallyTranslationInvariantOn (g : ℝ → ℝ) (left right : ℝ) : Prop :=
  ∀ A B D : ℝ, 0 < D → left < A - 3 * D → A ≤ B → B + 3 * D < right →
    (∫ t in Set.Ico A B, g t) = ∫ t in Set.Ico (A + D) (B + D), g t

def ConstantDensityOn (g : ℝ → ℝ) (left right : ℝ) : Prop :=
  ∃ c ∈ Set.Icc (0 : ℝ) 1,
    ∀ᵐ t ∂volume.restrict (Set.Icc left right), g t = c

end Erdos197Density

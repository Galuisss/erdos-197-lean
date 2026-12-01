import Erdos197Density.DifferenceCounts
import Erdos197Density.Rows.Bounds

/-! Uniform finite-row estimates consumed by the numerical window cuts. -/

namespace Erdos197Density

def SingleDifferenceBound (budget upper : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ M₀ : ℕ,
    ∀ M : ℕ, M₀ ≤ M → ∀ w : Rows.Row M,
      Rows.RealizableRow M (Rows.extend w) → Rows.holeFraction w ≤ budget + δ →
        Rows.normalizedPairCount w 960 ≤ upper + ε

def DiscordanceStatement : Prop :=
  SingleDifferenceBound (1 / 66) (266592 / 1000000) ∧
  SingleDifferenceBound (1 / 43) (332288 / 1000000)

/-- Genuine cut rows with a vanishing hole-budget and pair-count error. -/
structure RowCutSequence (budget lowerBound : ℝ) (q : ℕ) where
  length : ℕ → ℕ
  row : ∀ i, Rows.Row (length i)
  error : ℕ → ℝ
  modulus_pos : 0 < q
  length_pos : ∀ i, 0 < length i
  length_tendsto : Filter.Tendsto length Filter.atTop Filter.atTop
  realizable : ∀ i, Rows.RealizableRow (length i) (Rows.extend (row i))
  error_tendsto : Filter.Tendsto error Filter.atTop (nhds 0)
  holes : ∀ i, Rows.holeFraction (row i) ≤ budget + error i
  pairs : ∀ i, lowerBound - error i ≤ Rows.normalizedPairCount (row i) q

/-- The modulus-average and joint row certificate bound every attainable cut lower bound. -/
def JointDifferenceBound (budget upper : ℝ) : Prop :=
  ∀ lowerBound : ℝ,
    (∀ K : ℕ, Nonempty (RowCutSequence budget lowerBound (2 ^ (K + 1) * 960))) →
      lowerBound ≤ upper

def JointDifferenceBounds : Prop :=
  JointDifferenceBound (2 / 41) (463062 / 1000000) ∧
  JointDifferenceBound (1 / 18) (493890 / 1000000)

end Erdos197Density

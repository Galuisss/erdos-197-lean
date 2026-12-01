import Erdos197Density.Basic

/-! Phase partitions for the one-split discrepancy statement. -/

namespace Erdos197Density

/-- Endpoints include both ends of the phase interval. -/
structure PhasePartition where
  cuts : Finset ℝ
  left_mem : 1 ∈ cuts
  right_mem : 2 ∈ cuts
  bounds : ∀ a ∈ cuts, 1 ≤ a ∧ a ≤ 2
  color : ℝ → Bool

def PhasePartition.IsLeaf (G : PhasePartition) (a b : ℝ) : Prop :=
  a ∈ G.cuts ∧ b ∈ G.cuts ∧ a < b ∧
    ∀ c ∈ G.cuts, a < c → b ≤ c

def PhasePartition.AtMostOneSplit (G H : PhasePartition) : Prop :=
  H.cuts = G.cuts ∨ ∃ a b u v : ℝ,
    G.IsLeaf a b ∧ a < u ∧ u < v ∧ v < b ∧
      H.cuts = insert u (insert v G.cuts)

/-- Retained principal colors agree with the nominal color of every layer leaf. -/
def RetainsLayerColors (grids : ℕ → PhasePartition) (R B : Set ℕ) : Prop :=
  R ⊆ Positives ∧ B ⊆ Positives ∧
    ∀ (k : ℕ) (a b : ℝ) (n : ℕ), (grids k).IsLeaf a b →
      (2 : ℝ) ^ k * a ≤ n → (n : ℝ) < 2 ^ k * b →
        (n ∈ R → (grids k).color a = true) ∧
        (n ∈ B → (grids k).color a = false)

noncomputable def principalDiscrepancy (R B : Set ℕ) (X : ℕ) : ℝ :=
  max |(count R X : ℝ) - (X : ℝ) / 2|
      |(count B X : ℝ) - (X : ℝ) / 2|

def OneSplitStatement : Prop :=
  ∀ (grids : ℕ → PhasePartition) (R B : Set ℕ),
    (grids 0).cuts = {1, 2} →
    (∀ k, (grids k).AtMostOneSplit (grids (k + 1))) →
    RetainsLayerColors grids R B →
    ∃ C : ℝ, 0 < C ∧ ∃ᶠ X : ℕ in Filter.atTop,
      2 ≤ X ∧ C * ((X : ℝ) / Real.log X) ≤ principalDiscrepancy R B X

end Erdos197Density

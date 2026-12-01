import Erdos197Density.Construction

/-! Nominal colors at real positions and the full set of physical boundaries. -/

namespace Erdos197Density.PhaseEvolution

noncomputable section
open Classical

def realLayer (v : ℝ) : ℕ := Nat.log 2 ⌊v⌋₊

def nominalAtReal (F : PhaseEvolution) (k : ℕ) (u : ℝ) : PrincipalColor :=
  let index := ((F.phases k).filter (fun a : ℚ => (a : ℝ) ≤ u)).card - 1
  if (k + index) % 2 = 0 then
    .red
  else .blue

def nominalColorReal (F : PhaseEvolution) (v : ℝ) : PrincipalColor :=
  F.nominalAtReal (realLayer v) (v / (2 : ℝ) ^ realLayer v)

def physicalBoundary (F : PhaseEvolution) (v : ℝ) : Prop :=
  ∃ (k : ℕ) (a : ℚ), a ∈ F.phases k ∧ v = (2 : ℝ) ^ k * (a : ℝ)

def phaseLeaf (F : PhaseEvolution) (k : ℕ) (a b : ℚ) : Prop :=
  a ∈ F.phases k ∧ b ∈ insert 2 (F.phases k) ∧ a < b ∧
    ∀ c ∈ insert 2 (F.phases k), a < c → b ≤ c

end
end Erdos197Density.PhaseEvolution

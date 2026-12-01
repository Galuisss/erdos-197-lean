import Erdos197Density.Stages

/-! Sets and order keys of the three-color construction. -/

namespace Erdos197Density

/-- Left endpoints in each layer and the middle child of a split at its upper end. -/
structure PhaseEvolution where
  phases : ℕ → Finset ℚ
  middleChild : ℕ → Option (ℚ × ℚ)

namespace PhaseEvolution

noncomputable section
open Classical

def layer (n : ℕ) : ℕ := Nat.log 2 n

def phase (n : ℕ) : ℚ := (n : ℚ) / 2 ^ layer n

def leafIndex (F : PhaseEvolution) (k : ℕ) (u : ℚ) : ℕ :=
  ((F.phases k).filter (· ≤ u)).card - 1

def nominalAt (F : PhaseEvolution) (k : ℕ) (u : ℚ) : PrincipalColor :=
  if (k + F.leafIndex k u) % 2 = 0 then .red else .blue

def nominalColor (F : PhaseEvolution) (n : ℕ) : PrincipalColor :=
  F.nominalAt (layer n) (phase n)

def rayBirth (F : PhaseEvolution) (a : ℚ) : ℕ :=
  sInf {k : ℕ | a ∈ F.phases k}

def lastSelectionChange (k : ℕ) : ℕ :=
  Nat.findGreatest (fun s => stageOperation s = some .changeSelections) (layerStage k)

def nextHeightColor (s : ℕ) : PrincipalColor :=
  match stageOperation (s + 20) with
  | some (.increaseHeight color) => color
  | _ => .red

def selectedBoundary (F : PhaseEvolution) (k : ℕ) (a : ℚ) : Prop :=
  a ∈ F.phases k ∧
    let birth := F.rayBirth a
    let change := lastSelectionChange k
    if stageOperation change = some .changeSelections ∧ birth ≤ stageExponent change then
      k ≤ stageExponent change + 1 ∨ F.nominalAt k a = nextHeightColor change
    else if birth = 0 then k % 2 = 0
    else (k - birth) % 2 = 1

def boundaryPoints (F : PhaseEvolution) : Set ℕ :=
  {n | ∃ (k : ℕ) (a : ℚ), F.selectedBoundary k a ∧
    |(n : ℝ) - 2 ^ k * (a : ℝ)| ≤ boundaryWidth (2 ^ k * (a : ℝ))}

def transitionPoints (F : PhaseEvolution) : Set ℕ :=
  {n | ∃ (k : ℕ) (a b : ℚ), F.middleChild k = some (a, b) ∧
    2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧
    2 ^ k * (a : ℝ) - boundaryWidth (2 ^ k) ≤ n ∧
    (n : ℝ) ≤ 2 ^ k * (b : ℝ) + boundaryWidth (2 ^ k)}

/-- The right endpoint of the leaf containing a phase, including phase two. -/
def rightEndpoint (F : PhaseEvolution) (k : ℕ) (u b : ℚ) : Prop :=
  b ∈ insert 2 (F.phases k) ∧ u < b ∧
    ∀ c ∈ insert 2 (F.phases k), u < c → b ≤ c

def changingAddress (color : PrincipalColor) (s n : ℕ) : Prop :=
  ⌊heightAtStage color (s - 1) + (binaryAddress n : ℝ)⌋ ≠
    ⌊heightAtStage color s + (binaryAddress n : ℝ)⌋

def heightPoints (F : PhaseEvolution) : Set ℕ :=
  {n | n ∉ F.boundaryPoints ∧ ∃ (s : ℕ) (color : PrincipalColor),
    stageOperation s = some (.increaseHeight color) ∧
    s - 3 ≤ layerStage (layer n) ∧ layerStage (layer n) ≤ s + 2 ∧
    F.nominalColor n = color ∧ changingAddress color s n ∧
    ∃ b : ℚ, F.rightEndpoint (layer n) (phase n) b ∧
      (n : ℝ) < 2 ^ layer n * (b : ℝ) -
        10 * boundaryWidth (2 ^ layer n * (b : ℝ))}

def transferred (F : PhaseEvolution) : Set ℕ :=
  F.boundaryPoints ∪ F.transitionPoints ∪ F.heightPoints

def liftedPoint (tailIndex n : ℕ) : ℕ := n + stageBoundary tailIndex - 1

def red (F : PhaseEvolution) (tailIndex : ℕ) : Set ℕ :=
  {n | 1 ≤ n ∧ F.nominalColor (liftedPoint tailIndex n) = .red ∧
    liftedPoint tailIndex n ∉ F.transferred}

def blue (F : PhaseEvolution) (tailIndex : ℕ) : Set ℕ :=
  {n | 1 ≤ n ∧ F.nominalColor (liftedPoint tailIndex n) = .blue ∧
    liftedPoint tailIndex n ∉ F.transferred}

def exceptional (F : PhaseEvolution) (tailIndex : ℕ) : Set ℕ :=
  {n | 1 ≤ n ∧ liftedPoint tailIndex n ∈ F.transferred}

def principalKey (color : PrincipalColor) (n : ℕ) : ℤ ×ₗ ℝ :=
  let address := (binaryAddress n : ℝ)
  toLex (⌊heightAtStage color (layerStage (layer n)) + address⌋, address)

end
end PhaseEvolution
end Erdos197Density

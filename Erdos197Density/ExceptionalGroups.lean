import Erdos197Density.Construction
import Erdos197Density.KeyOrder

/-! The finite groups and ordering keys for the exceptional set. -/

namespace Erdos197Density

inductive GroupLabel where
  | operation (stage : ℕ)
  | change (stage : ℕ)
  | boundary (layer : ℕ) (phase : ℚ)
  deriving DecidableEq, Inhabited

namespace PhaseEvolution

noncomputable section
open Classical

def heightPointsAt (F : PhaseEvolution) (s : ℕ) : Set ℕ :=
  {n | n ∉ F.boundaryPoints ∧ ∃ color : PrincipalColor,
    stageOperation s = some (.increaseHeight color) ∧
    s - 3 ≤ layerStage (layer n) ∧ layerStage (layer n) ≤ s + 2 ∧
    F.nominalColor n = color ∧ changingAddress color s n ∧
    ∃ b : ℚ, F.rightEndpoint (layer n) (phase n) b ∧
      (n : ℝ) < 2 ^ layer n * (b : ℝ) -
        10 * boundaryWidth (2 ^ layer n * (b : ℝ))}

def transitionPointsAt (F : PhaseEvolution) (s : ℕ) : Set ℕ :=
  {n | ∃ (k : ℕ) (a b : ℚ), layerStage k = s ∧
    F.middleChild k = some (a, b) ∧ 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧
    2 ^ k * (a : ℝ) - boundaryWidth (2 ^ k) ≤ n ∧
    (n : ℝ) ≤ 2 ^ k * (b : ℝ) + boundaryWidth (2 ^ k)}

def boundaryCenter (k : ℕ) (a : ℚ) : ℚ := 2 ^ k * a

def boundaryInterval (F : PhaseEvolution) (k : ℕ) (a : ℚ) : Set ℕ :=
  {n | F.selectedBoundary k a ∧
    |(n : ℝ) - (boundaryCenter k a : ℝ)| ≤ boundaryWidth (boundaryCenter k a)}

def isTransferStage (s : ℕ) : Prop :=
  stageOperation s = some .split ∨
    ∃ color, stageOperation s = some (.increaseHeight color)

def inOperationRange (s k : ℕ) (a : ℚ) : Prop :=
  (stageBoundary (s - 5) : ℚ) ≤ boundaryCenter k a ∧
    boundaryCenter k a < stageBoundary (s + 5)

def inChangeRange (s k : ℕ) : Prop :=
  stageExponent s - 2 ≤ k ∧ k ≤ stageExponent s + 3

def reservedBoundary (k : ℕ) (a : ℚ) : Prop :=
  (∃ s, isTransferStage s ∧ inOperationRange s k a) ∨
    (∃ s, stageOperation s = some .changeSelections ∧ inChangeRange s k)

def rawGroupSupport (F : PhaseEvolution) : GroupLabel → Set ℕ
  | .operation s =>
      if isTransferStage s then
        F.heightPointsAt s ∪ F.transitionPointsAt s ∪
          {n | ∃ (k : ℕ) (a : ℚ), inOperationRange s k a ∧ n ∈ F.boundaryInterval k a}
      else ∅
  | .change s =>
      if stageOperation s = some .changeSelections then
        {n | ∃ (k : ℕ) (a : ℚ), inChangeRange s k ∧ n ∈ F.boundaryInterval k a}
      else ∅
  | .boundary k a =>
      if reservedBoundary k a then ∅ else F.boundaryInterval k a

def groupSupport (F : PhaseEvolution) (tailIndex : ℕ) (label : GroupLabel) : Set ℕ :=
  F.rawGroupSupport label ∩ Set.Ici (stageBoundary tailIndex)

def elementGroup (F : PhaseEvolution) (tailIndex n : ℕ) : GroupLabel :=
  Classical.epsilon (fun label => n ∈ F.groupSupport tailIndex label)

def groupMinimum (F : PhaseEvolution) (tailIndex : ℕ) (label : GroupLabel) : ℕ :=
  sInf (F.groupSupport tailIndex label)

def exceptionalGroupIndex (F : PhaseEvolution) (tailIndex n : ℕ) : ℕ :=
  F.groupMinimum tailIndex (F.elementGroup tailIndex n)

def elementCenter (F : PhaseEvolution) (n : ℕ) : ℚ :=
  Classical.epsilon (fun center => ∃ (k : ℕ) (a : ℚ),
    n ∈ F.boundaryInterval k a ∧ center = boundaryCenter k a)

def exceptionalLocalKey (F : PhaseEvolution) (tailIndex n : ℕ) : ℚᵒᵈ ×ₗ ℚ :=
  let center := match F.elementGroup tailIndex n with
    | .change _ => F.elementCenter n
    | _ => 0
  toLex (OrderDual.toDual center, binaryAddress n)

def exceptionalKey (F : PhaseEvolution) (tailIndex n : ℕ) : ℕ ×ₗ (ℚᵒᵈ ×ₗ ℚ) :=
  groupKey (F.exceptionalGroupIndex tailIndex) (F.exceptionalLocalKey tailIndex)
    (liftedPoint tailIndex n)

end
end PhaseEvolution
end Erdos197Density

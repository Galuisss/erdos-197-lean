import Erdos197Density.Binary

/-! The stage timetable and width functions of the principal construction. -/

namespace Erdos197Density

inductive PrincipalColor where
  | red
  | blue
  deriving DecidableEq

inductive StageOperation where
  | split
  | changeSelections
  | increaseHeight (color : PrincipalColor)
  deriving DecidableEq

noncomputable def stageLength (l : ℕ) : ℕ :=
  1000 + ⌈240 * Real.logb 2 (l + 2)⌉₊

noncomputable def stageExponent : ℕ → ℕ
  | 0 => 0
  | l + 1 => stageExponent l + stageLength l

noncomputable def stageBoundary (l : ℕ) : ℕ := 2 ^ stageExponent l

def stageOperation (s : ℕ) : Option StageOperation :=
  if s % 60 = 20 then some .split
  else if s % 60 = 40 then some .changeSelections
  else if 0 < s ∧ s % 60 = 0 then
    some (.increaseHeight (if s / 60 % 2 = 1 then .red else .blue))
  else none

noncomputable def layerStage (k : ℕ) : ℕ :=
  sInf {l : ℕ | k < stageExponent (l + 1)}

noncomputable def splitAtLayer (k : ℕ) : Prop :=
  let s := layerStage k
  stageOperation s = some .split ∧ k < stageExponent s + stageLength s / 2

noncomputable def boundaryWidth (v : ℝ) : ℝ :=
  v / (1 + Real.logb 2 v) ^ 100

noncomputable def heightModulus (j : ℕ) : ℕ :=
  2 ^ ⌈Real.logb 2 ((j : ℝ) * ⌈Real.logb 2 (j + 1)⌉₊)⌉₊

def heightIncreaseCount (color : PrincipalColor) (stage : ℕ) : ℕ :=
  match color with
  | .red => (stage + 60) / 120
  | .blue => stage / 120

noncomputable def heightAtStage (color : PrincipalColor) (stage : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (heightIncreaseCount color stage), 1 / (heightModulus j : ℝ)

/-- The finite binary address agrees with the infinite sum of reversed bits. -/
def binaryAddress (n : ℕ) : ℚ :=
  (binaryRank (Nat.size n) n : ℚ) / 2 ^ Nat.size n

end Erdos197Density

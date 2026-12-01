import Erdos197Density.Basic

/-! Trimmed source windows for the alpha cut. -/

noncomputable section

namespace Erdos197Density

open Classical

def alphaFullTrim (Y : Finset ℕ) (X B : ℕ) : Finset ℕ :=
  Y.filter (fun y => 6 * B ≤ y ∧ y + 3 * B ≤ X)

def alphaMiddleTrim (Y : Finset ℕ) (X B : ℕ) : Finset ℕ :=
  Y.filter (fun y => X / 2 + 3 * B + 2 ≤ y ∧ y + 3 * B ≤ (3 * X) / 4)

def alphaLowerTargets (X modulus residue : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n => 3 * n < 2 * X ∧ n % modulus = residue)

def alphaUpperTargets (X modulus residue : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n => 2 * X < 3 * n ∧ n % modulus = residue)

end Erdos197Density

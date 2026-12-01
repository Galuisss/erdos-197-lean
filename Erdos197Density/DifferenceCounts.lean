import Erdos197Density.Rows

/-! Finite difference counts and the sampled functions used for modulus averaging. -/

namespace Erdos197Density.Rows

def residueMarkCount {n : ℕ} (f : Fin n → Bool) (q r : ℕ) (mark : Bool) : ℕ :=
  (Finset.univ.filter (fun i => i.val % q = r ∧ f i = mark)).card

def opportunityCount (n q r : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => i.val % q = r)).card

def residueOptionCount {n : ℕ} (w : Row n) (q r : ℕ) (mark : Option Bool) : ℕ :=
  (Finset.univ.filter (fun i => i.val % q = r ∧ w i = mark)).card

noncomputable def expectedOneCount {n : ℕ} (w : Row n) (q r : ℕ) : ℝ :=
  (residueOptionCount w q r (some true) : ℝ) + (residueOptionCount w q r none : ℝ) / 2

noncomputable def expectedResidueFraction {n : ℕ} (w : Row n) (q r : ℕ) : ℝ :=
  expectedOneCount w q r / (opportunityCount n q r : ℝ)

noncomputable def holeFraction {n : ℕ} (w : Row n) : ℝ := (holeCount w : ℝ) / n

/-- The paper sets the expected count to zero at zero and out-of-range gaps. -/
def expectedDiscordance {n : ℕ} (w : Row n) (gap : ℕ) : ℚ :=
  if 0 < gap ∧ gap < n then (score w gap : ℚ) / 2 else 0

noncomputable def normalizedPairCount {n : ℕ} (w : Row n) (q : ℕ) : ℝ :=
  (2 * q : ℝ) / (n : ℝ) ^ 2 *
    ∑ d ∈ Finset.Icc 1 (n / q), (expectedDiscordance w (q * d) : ℝ)

noncomputable def sampledProfile {n : ℕ} (w : Row n) (q : ℕ) (t : ℝ) : ℝ :=
  (expectedDiscordance w (q * ⌊(n : ℝ) * t / q⌋₊) : ℝ) / n

noncomputable def samplePoint (n q : ℕ) (t : ℝ) : ℝ :=
  let gap : ℕ := q * ⌊(n : ℝ) * t / q⌋₊
  (gap : ℝ) / n

noncomputable def truncatedProfile {n : ℕ} (w : Row n) (q : ℕ) : ℝ → ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator (sampledProfile w q)

end Erdos197Density.Rows

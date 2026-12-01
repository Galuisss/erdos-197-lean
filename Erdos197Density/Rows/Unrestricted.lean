import Erdos197Density.Rows.DP

/-! Unrestricted coupled-difference bounds, including independently marked holes. -/

namespace Erdos197Density.Rows

open scoped BigOperators

private def onePotential : Option Bool → Option Bool → ℕ
  | none, none => 6
  | none, some _ => 8
  | some _, none => 10
  | some a, some b => if a = b then 12 else 8

def chainPotential (length : ℕ) (a b : Option Bool) : ℕ :=
  if length = 0 then 0 else if length = 1 then onePotential a b else
    if length % 2 = 0 then
      match a, b with
      | none, none => 10 * length - 6
      | none, some _ => 10 * length - 4
      | some _, none => 10 * length - 2
      | some _, some _ => 10 * length
    else
      match a, b with
      | none, none => 10 * length - 8
      | none, some _ => 10 * length - 2
      | some _, none => 10 * length - 4
      | some a, some b => if a = b then 10 * length + 2 else 10 * length - 2

theorem chainPotential_step (length : ℕ) (a b c : Option Bool) :
    2 * pairScore b c + 4 * pairScore a c + chainPotential length b c ≤
      chainPotential (length + 1) a b := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;>
    simp only [chainPotential, onePotential, pairScore, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, reduceCtorEq] <;>
    split_ifs <;> omega

def unrestrictedJointChain (length : ℕ) : ℕ :=
  8 * (length - 2) + 4 * (length / 2)

theorem chainPotential_initial (length : ℕ) (a b : Option Bool) :
    2 * pairScore a b + chainPotential length a b ≤ unrestrictedJointChain (length + 2) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    simp only [chainPotential, onePotential, pairScore, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, reduceCtorEq, unrestrictedJointChain] <;>
    split_ifs <;> omega

def chainTail (w : ℕ → Option Bool) (length : ℕ) : ℕ :=
  ∑ i ∈ Finset.range length,
    (2 * pairScore (w (i + 1)) (w (i + 2)) + 4 * pairScore (w i) (w (i + 2)))

theorem chainTail_succ (w : ℕ → Option Bool) (length : ℕ) :
    chainTail w (length + 1) = 2 * pairScore (w 1) (w 2) + 4 * pairScore (w 0) (w 2) +
      chainTail (fun i => w (i + 1)) length := by
  simp only [chainTail, Finset.sum_range_succ', Nat.zero_add]
  simp only [Nat.add_assoc, Nat.add_comm 1]
  omega

theorem chainTail_le_potential (w : ℕ → Option Bool) (length : ℕ) :
    chainTail w length ≤ chainPotential length (w 0) (w 1) := by
  induction length generalizing w with
  | zero => simp [chainTail, chainPotential]
  | succ length ih =>
    rw [chainTail_succ]
    have h := ih (fun i => w (i + 1))
    simp only [Nat.zero_add] at h
    exact (Nat.add_le_add_left h _).trans (chainPotential_step length (w 0) (w 1) (w 2))

theorem indexJointScore_chain (w : ℕ → Option Bool) (length : ℕ) :
    indexJointScore w (length + 2) 1 = 2 * pairScore (w 0) (w 1) + chainTail w length := by
  have he : length + 2 - 1 = length + 1 := by omega
  simp only [indexJointScore, indexScore, he, Nat.mul_one, Nat.add_sub_cancel_right]
  rw [Finset.sum_range_succ']
  simp only [Nat.zero_add, Nat.add_assoc]
  unfold chainTail
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem indexJointScore_le_unrestricted_chain (w : ℕ → Option Bool) (length : ℕ) :
    indexJointScore w length 1 ≤ unrestrictedJointChain length := by
  obtain _ | _ | length := length
  · simp [indexJointScore, indexScore, unrestrictedJointChain]
  · simp [indexJointScore, indexScore, unrestrictedJointChain]
  · rw [indexJointScore_chain]
    exact (Nat.add_le_add_left (chainTail_le_potential w length) _).trans
      (chainPotential_initial length (w 0) (w 1))

def unrestrictedBound (kind : ScoreKind) (gap length : ℕ) : ℕ :=
  match kind with
  | .single => 2 * (length - gap)
  | .joint => ∑ residue ∈ Finset.range gap, unrestrictedJointChain (residueLength length gap residue)

theorem unrestricted_boundForRows (kind : ScoreKind) (gap length holes : ℕ) (hgap : 0 < gap) :
    BoundForRows kind gap length holes (unrestrictedBound kind gap length) := by
  intro w _ _
  cases kind
  · exact indexScore_le_trivial w length gap
  · change indexIntegerScore .joint w length gap ≤ _
    rw [show gap = gap * 1 by omega, indexIntegerScore_residues .joint w length gap 1 hgap]
    simp only [unrestrictedBound, Nat.mul_one]
    apply Finset.sum_le_sum
    intro residue _
    exact indexJointScore_le_unrestricted_chain _ _

end Erdos197Density.Rows

import Erdos197Density.PairCountFractions
import Erdos197Density.IntervalRowLimits

namespace Erdos197Density

open Rows
noncomputable section
open Classical

/-- Expected counts normalized by the average opportunity size differ by at most one lattice cell. -/
theorem Rows.expectedResidueFraction_ideal_error {n q r : ℕ} (w : Row n)
    (hn : 0 < n) (hq : 0 < q) (hr : r < q) :
    |expectedResidueFraction w q r - (q : ℝ) * expectedOneCount w q r / n| ≤ (q : ℝ) / n := by
  let p := expectedResidueFraction w q r
  have hp : 0 ≤ p ∧ p ≤ 1 :=
    ⟨expectedResidueFraction_nonneg w q r, expectedResidueFraction_le_one w q r⟩
  have hmul := expectedResidueFraction_mul_opportunity w q r
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have heq : (q : ℝ) * expectedOneCount w q r / n - p =
      p * ((q : ℝ) * opportunityCount n q r - n) / n := by
    rw [← hmul]
    dsimp only [p]
    field_simp
  rw [abs_sub_comm, heq, abs_div, abs_mul, abs_of_pos hnR, abs_of_nonneg hp.1]
  apply div_le_div_of_nonneg_right _ hnR.le
  have hround := Rows.opportunityCount_error hq hr (n := n)
  have hh := mul_le_mul_of_nonneg_left hround hp.1
  have hpq := mul_le_mul_of_nonneg_right hp.2 (Nat.cast_nonneg (α := ℝ) q)
  nlinarith

/-- The mark mass in a row class is its physical prefix mass plus half its hole mass. -/
theorem Rows.expectedOneMass_ofRank_initial (S : Set ℕ) (rank : ℕ → ℕ)
    (cut X q r : ℕ) (hr : r < q) :
    (q : ℝ) * expectedOneCount (ofRank S rank cut 1 1 X) q r / X =
      (q : ℝ) * (intervalResidueCount (rankPrefix S rank cut) 1 X q (1 + r) : ℝ) / X +
      ((q : ℝ) * (intervalResidueCount Sᶜ 1 X q (1 + r) : ℝ) / X) / 2 := by
  unfold expectedOneCount
  rw [residueOptionCount_ofRank_true _ _ _ _ _ _ _ le_rfl hr,
    residueOptionCount_ofRank_none _ _ _ _ _ _ _ le_rfl hr,
    show 1 + X - 1 = X by omega]
  ring

end
end Erdos197Density

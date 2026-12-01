import Erdos197Density.AlphaReflection
import Erdos197Density.NumericCuts

namespace Erdos197Density

/-- The three companion budgets give the exact alpha-cut loss. -/
theorem alpha_companion_loss_bound {h : ℝ} (hh : h ≤ 2 / 41) :
    2 * (h - 1 / 99) + 4 * (5 * h / 6 - 3 / 172) + 2 * (2 * h / 3) ≤ 41057 / 174537 := by
  linarith

/-- The full-window stopping branch exceeds the desired marked-or-missing fraction. -/
theorem alpha_full_branch_lower
    {h error full half quarter middle hc h₁ h₂ low high total : ℝ}
    (hh : h ≤ 2 / 41) (he : 0 ≤ error)
    (hfull : 25 / 41 - error ≤ full) (hhalf : half ≤ 8 / 41 + error)
    (hquarter : quarter ≤ 1 / 4 + error) (hmiddle : full - half - quarter ≤ middle)
    (hcompc : hc ≤ h - 1 / 99 + error)
    (hcomp₁ : h₁ ≤ 5 * h / 6 - 3 / 172 + error)
    (hcomp₂ : h₂ ≤ 2 * h / 3 + error)
    (hlow : (2 / 3) * full - 2 * hc - error ≤ low)
    (hhigh : (4 / 3) * middle - 4 * h₁ - 2 * h₂ - error ≤ high)
    (htotal : low + high - error ≤ total) :
    16 / 41 + 94 / 174537 - 16 * error ≤ total := by
  have hbudget := alpha_companion_loss_bound hh
  linarith

/-- Fair hole marks convert the two cut constraints into the alpha pair-count interval. -/
theorem alpha_fair_fraction_bounds {visited holes error : ℝ} (he : 0 ≤ error)
    (hupper : visited ≤ 25 / 41 + error)
    (hlower : 16 / 41 - error ≤ visited + holes) (hholes : holes ≤ 2 / 41 + error) :
    15 / 41 - 2 * error ≤ visited + holes / 2 ∧
      visited + holes / 2 ≤ 26 / 41 + 2 * error := by
  constructor <;> linarith

/-- The joint row oracle closes the alpha contradiction once its actual fine cuts are supplied. -/
theorem alpha_le_of_jointDifferenceBound_and_cuts
    (hjoint : JointDifferenceBound (2 / 41) (463062 / 1000000))
    (hcuts : 39 / 41 ≤ alpha → ∀ K : ℕ,
      Nonempty (RowCutSequence (2 / 41) (780 / 1681) (2 ^ (K + 1) * 960))) :
    alpha ≤ 39 / 41 := by
  by_contra hbad
  have hb := hjoint (780 / 1681) (hcuts (le_of_lt (lt_of_not_ge hbad)))
  norm_num at hb

end Erdos197Density

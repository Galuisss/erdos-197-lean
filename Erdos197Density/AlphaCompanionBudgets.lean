import Erdos197Density.CountSplitting
import Erdos197Density.TraceWindowBounds

namespace Erdos197Density

open Filter
open scoped Topology
noncomputable section

private theorem scaled_two_parts_le (S : Set ℕ) {a b c q r X : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (q : ℝ) * (intervalResidueCount S a b q r : ℝ) / X +
      (q : ℝ) * (intervalResidueCount S b c q r : ℝ) / X ≤
      (q : ℝ) * (intervalResidueCount S a c q r : ℝ) / X + (q : ℝ) / X := by
  have hc : (intervalResidueCount S a b q r : ℝ) + intervalResidueCount S b c q r ≤
      intervalResidueCount S a c q r + 1 := by
    exact_mod_cast intervalResidueCount_two_parts_le S (q := q) (r := r) hab hbc
  have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ (q : ℝ) / X by positivity)
  convert hm using 1 <;> ring

private theorem scaled_three_parts_le (S : Set ℕ) {a b c d q r X : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (q : ℝ) * (intervalResidueCount S a b q r : ℝ) / X +
      (q : ℝ) * (intervalResidueCount S b c q r : ℝ) / X +
      (q : ℝ) * (intervalResidueCount S c d q r : ℝ) / X ≤
      (q : ℝ) * (intervalResidueCount S a d q r : ℝ) / X + 2 * (q : ℝ) / X := by
  have hc : (intervalResidueCount S a b q r : ℝ) + intervalResidueCount S b c q r +
      intervalResidueCount S c d q r ≤ intervalResidueCount S a d q r + 2 := by
    exact_mod_cast intervalResidueCount_three_parts_le S (q := q) (r := r) hab hbc hcd
  have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ (q : ℝ) / X by positivity)
  convert hm using 1 <;> ring

theorem Permutable.eventually_third_initial_holeMass_le {S : Set ℕ} (hS : Permutable S)
    (hwindows : ExplicitWindowStatement) {q r : ℕ} (hq : 0 < q) (hr : r < q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      (q : ℝ) * (intervalResidueCount Sᶜ 1 (X / 3) q r : ℝ) / X ≤
        (q : ℝ) * (intervalResidueCount Sᶜ 1 X q r : ℝ) / X - 1 / 99 + ε := by
  have ht := hS.eventually_third_tail_holeMass_ge hwindows hq hr (by linarith : 0 < ε / 2)
  have he := (tendsto_order.mp
    (tendsto_natCast_atTop_atTop.const_div_atTop (q : ℝ))).2 (ε / 2) (by linarith)
  filter_upwards [ht, he, eventually_ge_atTop 3] with X htail herr hX
  have hs := scaled_two_parts_le Sᶜ (q := q) (r := r) (X := X)
    (by omega : 1 ≤ X / 3) (Nat.div_le_self X 3)
  linarith

theorem Permutable.eventually_sixth_fourth_holeMass_le {S : Set ℕ} (hS : Permutable S)
    (hwindows : ExplicitWindowStatement) {q r : ℕ} (hq : 0 < q) (hr : r < q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      (q : ℝ) * (intervalResidueCount Sᶜ (X / 6) (X / 4) q r : ℝ) / X ≤
        (q : ℝ) * (intervalResidueCount Sᶜ 1 X q r : ℝ) / X -
          (1 - alpha) / 6 - 3 / 172 + ε := by
  have hi := hS.eventually_initial_div_residue_holeMass_ge
    (p := 6) (by decide) hq hr (by linarith : 0 < ε / 3)
  have ht := hS.eventually_fourth_tail_holeMass_ge hwindows hq hr (by linarith : 0 < ε / 3)
  have he := (tendsto_order.mp
    (tendsto_natCast_atTop_atTop.const_div_atTop (2 * (q : ℝ)))).2 (ε / 3) (by linarith)
  filter_upwards [hi, ht, he, eventually_ge_atTop 6] with X hinitial htail herr hX
  have hs := scaled_three_parts_le Sᶜ (q := q) (r := r) (X := X)
    (by omega : 1 ≤ X / 6) (Nat.div_le_div_left (by decide : 4 ≤ 6) (by decide : 0 < 4))
    (Nat.div_le_self X 4)
  linarith

theorem Permutable.eventually_third_half_holeMass_le {S : Set ℕ} (hS : Permutable S)
    {q r : ℕ} (hq : 0 < q) (hr : r < q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      (q : ℝ) * (intervalResidueCount Sᶜ (X / 3) (X / 2) q r : ℝ) / X ≤
        (q : ℝ) * (intervalResidueCount Sᶜ 1 X q r : ℝ) / X - (1 - alpha) / 3 + ε := by
  have hi := hS.eventually_initial_div_residue_holeMass_ge
    (p := 3) (by decide) hq hr (by linarith : 0 < ε / 2)
  have he := (tendsto_order.mp
    (tendsto_natCast_atTop_atTop.const_div_atTop (q : ℝ))).2 (ε / 2) (by linarith)
  filter_upwards [hi, he, eventually_ge_atTop 3] with X hinitial herr hX
  have hs := scaled_two_parts_le Sᶜ (q := q) (r := r) (X := X)
    (by omega : 1 ≤ X / 3) (Nat.div_le_div_left (by decide : 2 ≤ 3) (by decide : 0 < 2))
  have hm : (q : ℝ) * (intervalResidueCount Sᶜ 1 (X / 2) q r : ℝ) / X ≤
      (q : ℝ) * (intervalResidueCount Sᶜ 1 X q r : ℝ) / X := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact_mod_cast intervalCount_mono_bounds {n ∈ Sᶜ | n % q = r % q}
      le_rfl (Nat.div_le_self X 2)
  linarith

/-- The three physical hole budgets used by the alpha rank argument. -/
theorem Permutable.eventually_alpha_companion_holeMass_le {S : Set ℕ} (hS : Permutable S)
    (hwindows : ExplicitWindowStatement) {q r : ℕ} (hq : 0 < q) (hr : r < q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      (q : ℝ) * (intervalResidueCount (positiveComplement S) 1 (X / 3) q r : ℝ) / X ≤
        (q : ℝ) * (intervalResidueCount (positiveComplement S) 1 X q r : ℝ) / X - 1 / 99 + ε ∧
      (q : ℝ) * (intervalResidueCount (positiveComplement S) (X / 6) (X / 4) q r : ℝ) / X ≤
        (q : ℝ) * (intervalResidueCount (positiveComplement S) 1 X q r : ℝ) / X -
          (1 - alpha) / 6 - 3 / 172 + ε ∧
      (q : ℝ) * (intervalResidueCount (positiveComplement S) (X / 3) (X / 2) q r : ℝ) / X ≤
        (q : ℝ) * (intervalResidueCount (positiveComplement S) 1 X q r : ℝ) / X -
          (1 - alpha) / 3 + ε := by
  filter_upwards [hS.eventually_third_initial_holeMass_le hwindows hq hr hε,
    hS.eventually_sixth_fourth_holeMass_le hwindows hq hr hε,
    hS.eventually_third_half_holeMass_le hq hr hε] with X h₁ h₂ h₃
  simpa only [intervalResidueCount_positiveComplement] using And.intro h₁ (And.intro h₂ h₃)

end
end Erdos197Density

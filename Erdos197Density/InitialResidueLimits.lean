import Erdos197Density.TraceWindowBounds

namespace Erdos197Density

open Filter
open scoped Topology
noncomputable section

/-- Opportunity counts follow the normalized length of any moving closed interval. -/
theorem interval_opportunity_scaled_tendsto {X a b r : ℕ → ℕ} {q : ℕ} {v : ℝ}
    (hX : Tendsto X atTop atTop) (hq : 0 < q) (hr : ∀ i, r i < q)
    (ha : ∀ᶠ i in atTop, 1 ≤ a i) (hab : ∀ᶠ i in atTop, a i ≤ b i)
    (hlen : Tendsto (fun i => ((b i + 1 - a i : ℕ) : ℝ) / X i) atTop (nhds v)) :
    Tendsto (fun i => (q : ℝ) * (intervalResidueCount Positives (a i) (b i) q (r i) : ℝ) / X i)
      atTop (nhds v) := by
  have hXR : Tendsto (fun i => (X i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hX
  have herr : Tendsto (fun i => |(q : ℝ) *
      (intervalResidueCount Positives (a i) (b i) q (r i) : ℝ) / X i -
        ((b i + 1 - a i : ℕ) : ℝ) / X i|) atTop (nhds 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ (hXR.const_div_atTop (q : ℝ))
    filter_upwards [ha, hab] with i hai habi
    rw [← sub_div, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ X i by positivity)]
    exact div_le_div_of_nonneg_right
      (intervalResidueCount_positives_error hai habi hq (hr i)) (Nat.cast_nonneg _)
  have hzero : Tendsto (fun i => (q : ℝ) *
      (intervalResidueCount Positives (a i) (b i) q (r i) : ℝ) / X i -
        ((b i + 1 - a i : ℕ) : ℝ) / X i) atTop (nhds 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero, Real.norm_eq_abs] using herr
  have ht := hzero.add hlen
  simpa only [sub_add_cancel, zero_add] using ht

theorem initial_opportunity_div_scaled_tendsto {X : ℕ → ℕ}
    (hX : Tendsto X atTop atTop) {p : ℕ} (hp : 0 < p) {q r : ℕ}
    (hq : 0 < q) (hr : r < q) :
    Tendsto (fun i => (q : ℝ) * (intervalResidueCount Positives 1 (X i / p) q r : ℝ) / X i)
      atTop (nhds ((1 : ℝ) / p)) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hh := initial_opportunity_scaled_tendsto hX (one_div_pos.mpr hpR) hq hr
  simpa only [mul_one_div, Nat.floor_div_eq_div] using hh

theorem initial_last_quarter_opportunity_scaled_tendsto {X : ℕ → ℕ}
    (hX : Tendsto X atTop atTop) {q r : ℕ} (hq : 0 < q) (hr : r < q) :
    Tendsto (fun i => (q : ℝ) *
      (intervalResidueCount Positives ((3 * X i) / 4 + 1) (X i) q r : ℝ) / X i)
      atTop (nhds (1 / 4 : ℝ)) := by
  have hone : Tendsto (fun i => (X i : ℝ) / X i) atTop (nhds (1 : ℝ)) := by
    simpa only [Nat.div_one, Nat.cast_one, div_one] using nat_div_scaled_tendsto hX 1 (by decide)
  have hthree : Tendsto (fun i => ((3 * X i : ℕ) : ℝ) / X i) atTop (nhds (3 : ℝ)) := by
    convert hone.const_mul (3 : ℝ) using 1 <;> simp [mul_div_assoc]
  have hquarter : Tendsto (fun i => (((3 * X i) / 4 : ℕ) : ℝ) / X i) atTop (nhds (3 / 4 : ℝ)) := by
    have hh := (scaled_nat_div_tendsto hX 4 (by decide) hthree).div_const 4
    convert hh using 1
    funext i
    ring
  have hlen : Tendsto (fun i => ((X i + 1 - ((3 * X i) / 4 + 1) : ℕ) : ℝ) / X i)
      atTop (nhds (1 / 4 : ℝ)) := by
    have hh := hone.sub hquarter
    norm_num only at hh
    apply hh.congr'
    filter_upwards [] with i
    have hle : (3 * X i) / 4 ≤ X i := by omega
    rw [show X i + 1 - ((3 * X i) / 4 + 1) = X i - (3 * X i) / 4 by omega,
      Nat.cast_sub hle, sub_div]
  apply interval_opportunity_scaled_tendsto hX hq (fun _ => hr)
    (Eventually.of_forall (fun _ => by omega)) _ hlen
  filter_upwards [hX.eventually_ge_atTop 1] with i hi
  omega

/-- A common occupied residue limit gives the complementary initial hole mass. -/
theorem initial_residue_holeMass_tendsto {S : ℕ → Set ℕ} {X : ℕ → ℕ}
    (hX : Tendsto X atTop atTop) {q r : ℕ} (hq : 0 < q) (hr : r < q) {v : ℝ}
    (hpresent : Tendsto (fun i => residueDensityRatio (S i) (X i) q r) atTop (nhds v)) :
    Tendsto (fun i => (q : ℝ) * (intervalResidueCount (S i)ᶜ 1 (X i) q r : ℝ) / X i)
      atTop (nhds (1 - v)) := by
  have hop := initial_opportunity_div_scaled_tendsto hX (p := 1) (by decide) hq hr
  simp only [Nat.div_one, Nat.cast_one, div_one] at hop
  apply (hop.sub hpresent).congr'
  refine Eventually.of_forall (fun i => ?_)
  have hsum : (intervalResidueCount (S i) 1 (X i) q r : ℝ) +
      intervalResidueCount (S i)ᶜ 1 (X i) q r = intervalResidueCount Positives 1 (X i) q r := by
    exact_mod_cast intervalResidueCount_add_compl (S i) le_rfl hr
  change (q : ℝ) * (intervalResidueCount Positives 1 (X i) q r : ℝ) / X i -
    (q : ℝ) * (intervalResidueCount (S i) 1 (X i) q r : ℝ) / X i = _
  rw [← sub_div, ← mul_sub, ← hsum]
  ring

end
end Erdos197Density

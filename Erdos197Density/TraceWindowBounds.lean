import Erdos197Density.InitialScaleBounds

namespace Erdos197Density

open Filter
open scoped Topology
noncomputable section

theorem nat_div_scaled_tendsto {X : ℕ → ℕ} (hX : Tendsto X atTop atTop)
    (p : ℕ) (hp : 0 < p) :
    Tendsto (fun i => ((X i / p : ℕ) : ℝ) / X i) atTop (nhds ((1 : ℝ) / p)) := by
  have hraw : Tendsto (fun i => (X i : ℝ) / X i) atTop (nhds (1 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hX.eventually_gt_atTop 0] with i hi
    have hne : (X i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
    simp only [div_self hne]
  have ht := (scaled_nat_div_tendsto hX p hp hraw).div_const (p : ℝ)
  apply ht.congr'
  filter_upwards [hX.eventually_gt_atTop 0] with i hi
  have hne : (X i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

/-- A trace window bound transfers to the corresponding physical final fraction of an initial segment. -/
theorem eventually_residue_tail_holeMass_ge (S : Set ℕ) {C q r : ℕ}
    (hC : 0 < C) (hq : 0 < q) (hr : r < q) {lower : ℝ}
    (htrace : ∀ᶠ A : ℕ in atTop, lower * A ≤ (missingCount (ResidueTrace S q r) A (C * A) : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, lower / C - ε ≤
      (q : ℝ) * (intervalResidueCount Sᶜ (X / C) X q r : ℝ) / X := by
  let N := fun X : ℕ => X / C
  let A := fun X : ℕ => N X / q
  have hN := tendsto_nat_div_const C hC
  have hA := (tendsto_nat_div_const q hq).comp hN
  have hNscaled := nat_div_scaled_tendsto (tendsto_id : Tendsto (fun X : ℕ => X) atTop atTop) C hC
  have hAscaled := scaled_nat_div_tendsto (tendsto_id : Tendsto (fun X : ℕ => X) atTop atTop) q hq hNscaled
  have hXR : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlim := (hAscaled.const_mul lower).sub (hXR.const_div_atTop (2 * (q : ℝ)))
  simp only [mul_one_div, sub_zero] at hlim
  have hlo := (tendsto_order.mp hlim).1 (lower / C - ε) (by linarith)
  filter_upwards [hA.eventually htrace, hN.eventually_ge_atTop q, hlo] with X ht hNq hl
  have hb := trace_missingCount_le_residue_add_two S (C := C) hq hr hNq
  have hCN : C * N X ≤ X := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self X C
  have hm : intervalResidueCount Sᶜ (N X) (C * N X) q r ≤ intervalResidueCount Sᶜ (N X) X q r :=
    intervalCount_mono_bounds _ le_rfl hCN
  have hbR : (missingCount (ResidueTrace S q r) (A X) (C * A X) : ℝ) ≤
      intervalResidueCount Sᶜ (N X) (C * N X) q r + 2 := by exact_mod_cast hb
  have hmR : (intervalResidueCount Sᶜ (N X) (C * N X) q r : ℝ) ≤
      intervalResidueCount Sᶜ (N X) X q r := by exact_mod_cast hm
  dsimp only [Function.comp_apply, id] at ht hl
  dsimp only [A, N] at hbR hmR
  have hcount : lower * ((X / C / q : ℕ) : ℝ) - 2 ≤ (intervalResidueCount Sᶜ (X / C) X q r : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcount (Nat.cast_nonneg (α := ℝ) q)
  have hdiv := div_le_div_of_nonneg_right hmul (Nat.cast_nonneg (α := ℝ) X)
  have heq : lower * ((q : ℝ) * ((X / C / q : ℕ) : ℝ) / X) - 2 * (q : ℝ) / X =
      (q : ℝ) * (lower * ((X / C / q : ℕ) : ℝ) - 2) / X := by ring
  rw [heq] at hl
  exact hl.le.trans hdiv

theorem Permutable.eventually_third_tail_holeMass_ge {S : Set ℕ} (hS : Permutable S)
    (hwindows : ExplicitWindowStatement) {q r : ℕ} (hq : 0 < q) (hr : r < q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (1 / 99 : ℝ) - ε ≤
      (q : ℝ) * (intervalResidueCount Sᶜ (X / 3) X q r : ℝ) / X := by
  have ht : ∀ᶠ A : ℕ in atTop, (1 / 33 : ℝ) * A ≤
      (missingCount (ResidueTrace S q r) A (3 * A) : ℝ) := by
    filter_upwards [hwindows (ResidueTrace S q r) (hS.residueTrace q r hq)] with A hA
    linarith [hA.1]
  have hh := eventually_residue_tail_holeMass_ge S (C := 3) (by decide) hq hr ht hε
  norm_num at hh ⊢
  exact hh

theorem Permutable.eventually_fourth_tail_holeMass_ge {S : Set ℕ} (hS : Permutable S)
    (hwindows : ExplicitWindowStatement) {q r : ℕ} (hq : 0 < q) (hr : r < q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (3 / 172 : ℝ) - ε ≤
      (q : ℝ) * (intervalResidueCount Sᶜ (X / 4) X q r : ℝ) / X := by
  have ht : ∀ᶠ A : ℕ in atTop, (3 / 43 : ℝ) * A ≤
      (missingCount (ResidueTrace S q r) A (4 * A) : ℝ) := by
    filter_upwards [hwindows (ResidueTrace S q r) (hS.residueTrace q r hq)] with A hA
    linarith [hA.2]
  have hh := eventually_residue_tail_holeMass_ge S (C := 4) (by decide) hq hr ht hε
  norm_num at hh ⊢
  exact hh

end
end Erdos197Density

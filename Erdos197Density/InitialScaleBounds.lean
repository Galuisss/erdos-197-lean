import Erdos197Density.ResidueTraceLower
import Erdos197Density.NumericScales

namespace Erdos197Density

open Filter
open scoped Topology
noncomputable section
open Classical

theorem natFloor_mul_scaled_tendsto {X : ℕ → ℕ} (hX : Tendsto X atTop atTop)
    {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun i => (⌊(X i : ℝ) * s⌋₊ : ℝ) / X i) atTop (nhds s) := by
  have hXR : Tendsto (fun i => (X i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hX
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ (hXR.const_div_atTop (1 : ℝ))
  filter_upwards [hX.eventually_gt_atTop 0] with i hi
  have hp : (0 : ℝ) < X i := by exact_mod_cast hi
  have hle := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (X i)) hs)
  have hlt := Nat.lt_floor_add_one ((X i : ℝ) * s)
  have hscaled : (⌊(X i : ℝ) * s⌋₊ : ℝ) / X i ≤ s :=
    (div_le_iff₀ hp).mpr (by nlinarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hscaled)]
  have heq : -((⌊(X i : ℝ) * s⌋₊ : ℝ) / X i - s) =
      ((X i : ℝ) * s - (⌊(X i : ℝ) * s⌋₊ : ℝ)) / X i := by field_simp; ring
  rw [heq]
  apply div_le_div_of_nonneg_right _ hp.le
  linarith

theorem natFloor_mul_tendsto {X : ℕ → ℕ} (hX : Tendsto X atTop atTop)
    {s : ℝ} (hs : 0 < s) : Tendsto (fun i => ⌊(X i : ℝ) * s⌋₊) atTop atTop := by
  have hXR : Tendsto (fun i => (X i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hX
  have hp := Tendsto.atTop_mul_const hs hXR
  apply tendsto_atTop_atTop.mpr
  intro M
  obtain ⟨start, hstart⟩ := eventually_atTop.mp (hp.eventually_ge_atTop (M : ℝ))
  exact ⟨start, fun i hi => Nat.le_floor (hstart i hi)⟩

theorem initial_opportunity_scaled_tendsto {X : ℕ → ℕ} (hX : Tendsto X atTop atTop)
    {s : ℝ} (hs : 0 < s) {q r : ℕ} (hq : 0 < q) (hr : r < q) :
    Tendsto (fun i => (q : ℝ) * (intervalResidueCount Positives 1 ⌊(X i : ℝ) * s⌋₊ q r : ℝ) / X i)
      atTop (nhds s) := by
  let Y := fun i => ⌊(X i : ℝ) * s⌋₊
  have hY := natFloor_mul_tendsto hX hs
  have ho := interval_opportunity_ratio_tendsto (a := fun _ : ℕ => 1) (b := Y) (r := fun _ => r)
    hq (fun _ => hr) (Eventually.of_forall (fun _ => le_rfl)) (hY.eventually_ge_atTop 1)
    (by convert hY using 1; funext i; dsimp only [Y]; omega)
  simp only [Nat.add_sub_cancel] at ho
  have ht := ho.mul (natFloor_mul_scaled_tendsto hX hs.le)
  simp only [one_mul] at ht
  apply ht.congr'
  filter_upwards [hY.eventually_gt_atTop 0, hX.eventually_gt_atTop 0] with i hYi hXi
  have hyR : (Y i : ℝ) ≠ 0 := by exact_mod_cast hYi.ne'
  have hxR : (X i : ℝ) ≠ 0 := by exact_mod_cast hXi.ne'
  dsimp only [Y] at hyR ⊢
  field_simp

/-- The definition of alpha bounds hole mass on every fixed initial dilate and residue class. -/
theorem Permutable.eventually_initial_residue_holeMass_ge {S : Set ℕ} (hS : Permutable S)
    {s : ℝ} (hs : 0 < s) {q r : ℕ} (hq : 0 < q) (hr : r < q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, s * (1 - alpha) - ε ≤
      (q : ℝ) * (intervalResidueCount Sᶜ 1 ⌊(X : ℝ) * s⌋₊ q r : ℝ) / X := by
  let δ := ε / (2 * (s + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : δ * (2 * (s + 1)) = ε := by dsimp [δ]; field_simp
  have hδs : δ * s < ε := by nlinarith
  have hY := natFloor_mul_tendsto (tendsto_id : Tendsto (fun X : ℕ => X) atTop atTop) hs
  have hholes := hY.eventually (hS.eventually_residue_holeFraction_ge hq hr hδ)
  have hop := initial_opportunity_scaled_tendsto (tendsto_id : Tendsto (fun X : ℕ => X) atTop atTop) hs hq hr
  have hprod := hop.const_mul (1 - alpha - δ)
  have hlow := (tendsto_order.mp hprod).1 (s * (1 - alpha) - ε) (by nlinarith)
  have hOpos := (tendsto_order.mp hop).1 0 hs
  filter_upwards [hholes, hlow, hOpos, eventually_ge_atTop 1] with X hh hl hp hX
  dsimp only [id] at hh hl hp
  have hXR : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
  have hO : intervalResidueCount Positives 1 ⌊(X : ℝ) * s⌋₊ q r ≠ 0 := by
    intro hz
    simp only [hz, Nat.cast_zero, mul_zero, zero_div] at hp
    exact (lt_irrefl 0) hp
  have hOR : (intervalResidueCount Positives 1 ⌊(X : ℝ) * s⌋₊ q r : ℝ) ≠ 0 := by exact_mod_cast hO
  have hm := mul_le_mul_of_nonneg_right hh hp.le
  have heq : ((intervalResidueCount Sᶜ 1 ⌊(X : ℝ) * s⌋₊ q r : ℝ) /
      (intervalResidueCount Positives 1 ⌊(X : ℝ) * s⌋₊ q r : ℝ)) *
      ((q : ℝ) * (intervalResidueCount Positives 1 ⌊(X : ℝ) * s⌋₊ q r : ℝ) / X) =
      (q : ℝ) * (intervalResidueCount Sᶜ 1 ⌊(X : ℝ) * s⌋₊ q r : ℝ) / X := by field_simp
  rw [heq] at hm
  exact hl.le.trans hm

theorem Permutable.eventually_initial_div_residue_holeMass_ge {S : Set ℕ} (hS : Permutable S)
    {p : ℕ} (hp : 0 < p) {q r : ℕ} (hq : 0 < q) (hr : r < q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (1 - alpha) / (p : ℝ) - ε ≤
      (q : ℝ) * (intervalResidueCount Sᶜ 1 (X / p) q r : ℝ) / X := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hh := hS.eventually_initial_residue_holeMass_ge (one_div_pos.mpr hpR) hq hr hε
  simpa only [mul_one_div, Nat.floor_div_eq_div, div_mul_eq_mul_div, one_mul] using hh

end
end Erdos197Density

import Erdos197Density.NumericScales
import Erdos197Density.NumericReflection

namespace Erdos197Density

open Filter
open scoped Topology
noncomputable section
open Classical

theorem intervalResidueCount_children (S : Set ℕ) {a b q r : ℕ}
    (ha : 1 ≤ a) (hq : 0 < q) (hr : r < q) :
    intervalResidueCount S a b q r = intervalResidueCount S a b (2 * q) r +
      intervalResidueCount S a b (2 * q) (r + q) := by
  rw [intervalResidueCount_eq_filter S ha hr,
    intervalResidueCount_eq_filter S ha (by omega : r < 2 * q),
    intervalResidueCount_eq_filter S ha (by omega : r + q < 2 * q)]
  exact residue_filter_card_children_with _ (fun n => n ∈ S) hq hr

theorem window_residue_limits_coarsen {S : ℕ → Set ℕ} {N : ℕ → ℕ} {ratio v : ℝ} {q : ℕ}
    (hq : 0 < q) (hN : Tendsto N atTop atTop)
    (hlim : ∀ r : Fin (2 * q), Tendsto (fun i => windowResidueDensityRatio (S i) ratio (N i) (2 * q) r)
      atTop (nhds v)) :
    ∀ r : Fin q, Tendsto (fun i => windowResidueDensityRatio (S i) ratio (N i) q r)
      atTop (nhds v) := by
  intro r
  have ht := ((hlim ⟨r.val, by omega⟩).add (hlim ⟨r.val + q, by omega⟩)).div_const 2
  rw [show (v + v) / 2 = v by ring] at ht
  apply ht.congr'
  filter_upwards [hN.eventually_ge_atTop 1] with i hi
  unfold windowResidueDensityRatio
  rw [intervalResidueCount_children _ hi hq r.isLt]
  push_cast
  ring

theorem window_residue_holeFraction_tendsto {S : ℕ → Set ℕ} {N : ℕ → ℕ} {C q : ℕ} {v : ℝ}
    (hC : 2 ≤ C) (hq : 0 < q) (hN : Tendsto N atTop atTop)
    (hlim : ∀ r : Fin q, Tendsto (fun i => windowResidueDensityRatio (S i) C (N i) q r)
      atTop (nhds v)) (r : Fin q) :
    Tendsto (fun i => (intervalResidueCount (S i)ᶜ (N i) (C * N i) q r : ℝ) /
      (intervalResidueCount Positives (N i) (C * N i) q r : ℝ)) atTop (nhds (1 - v)) := by
  have hpresent : Tendsto (fun i => (q : ℝ) * (intervalResidueCount (S i) (N i) (C * N i) q r : ℝ) /
      ((C * N i + 1 - N i : ℕ) : ℝ)) atTop (nhds v) := by
    apply (hlim r).congr'
    filter_upwards [hN.eventually_ge_atTop 1] with i hi
    rw [windowResidueDensityRatio_nat _ (by omega) hi, window_length_eq (by omega : 1 ≤ C)]
  apply interval_missing_fraction_tendsto hq (fun _ => r.isLt) (hN.eventually_ge_atTop 1) _
    (window_length_tendsto hC hN) hpresent
  exact Eventually.of_forall (fun i => by
    have hh := Nat.mul_le_mul_right (N i) (show 1 ≤ C by omega)
    simpa only [one_mul] using hh)

theorem window_half_fraction_tendsto {C : ℕ} (hC : 3 ≤ C) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun i => (((C * N i) / 2 + 1 - N i : ℕ) : ℝ) / ((C * N i + 1 - N i : ℕ) : ℝ))
      atTop (nhds (((C : ℝ) - 2) / (2 * ((C : ℝ) - 1)))) := by
  have ht := (numeric_cut_mass_tendsto hC hN).const_mul (3 / 2 : ℝ)
  have hCne : (C : ℝ) - 1 ≠ 0 := by
    have hh : (3 : ℝ) ≤ C := by exact_mod_cast hC
    linarith
  have hlimit : (3 / 2 : ℝ) * (((C : ℝ) - 2) / (3 * ((C : ℝ) - 1))) =
      ((C : ℝ) - 2) / (2 * ((C : ℝ) - 1)) := by field_simp
  rw [hlimit] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun i => by
    have hL : 0 < C * N i + 1 - N i := by rw [window_length_eq (by omega : 1 ≤ C)]; omega
    have hLne : ((C * N i + 1 - N i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp)

/-- The lower-half opportunities have the same relative mass in every fixed class. -/
theorem window_half_opportunity_ratio_tendsto {C q : ℕ} (hC : 3 ≤ C) (hq : 0 < q)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (r : Fin q) :
    Tendsto (fun i => (intervalResidueCount Positives (N i) ((C * N i) / 2) q r : ℝ) /
      (intervalResidueCount Positives (N i) (C * N i) q r : ℝ)) atTop
      (nhds (((C : ℝ) - 2) / (2 * ((C : ℝ) - 1)))) := by
  have hNI : ∀ i, N i ≤ C * N i := fun i => by
    have hh := Nat.mul_le_mul_right (N i) (show 1 ≤ C by omega)
    simpa only [one_mul] using hh
  have hNJ : ∀ i, N i ≤ (C * N i) / 2 := fun i =>
    (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by
      have hh := Nat.mul_le_mul_right (N i) (show 2 ≤ C by omega)
      omega)
  have hI := interval_opportunity_ratio_tendsto hq (fun _ => r.isLt)
    (hN.eventually_ge_atTop 1) (Eventually.of_forall hNI) (window_length_tendsto (by omega) hN)
  have hJ := interval_opportunity_ratio_tendsto hq (fun _ => r.isLt)
    (hN.eventually_ge_atTop 1) (Eventually.of_forall hNJ) (window_half_length_tendsto hC hN)
  have ht := (hJ.mul (window_half_fraction_tendsto hC hN)).div hI (by norm_num : (1 : ℝ) ≠ 0)
  simp only [one_mul, div_one] at ht
  apply ht.congr'
  have hIpos := (tendsto_order.mp hI).1 0 (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hIpos, (window_length_tendsto (by omega : 2 ≤ C) hN).eventually_gt_atTop 0,
    (window_half_length_tendsto hC hN).eventually_gt_atTop 0] with i hi hLi hJi
  have hL : ((C * N i + 1 - N i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hLi.ne'
  have hH : (((C * N i) / 2 + 1 - N i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hJi.ne'
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hIO : intervalResidueCount Positives (N i) (C * N i) q r ≠ 0 := by
    intro hz
    simp only [hz, Nat.cast_zero, mul_zero, zero_div] at hi
    exact (lt_irrefl 0) hi
  have hIOR : (intervalResidueCount Positives (N i) (C * N i) q r : ℝ) ≠ 0 := by exact_mod_cast hIO
  simp only [Pi.div_apply]
  field_simp

/-- A hole fraction below the reflected mass ensures that a one-third source threshold is attained. -/
theorem eventually_numeric_threshold_attainable {S : ℕ → Set ℕ} {N : ℕ → ℕ} {C q : ℕ} {v : ℝ}
    (hC : 3 ≤ C) (hq : 0 < q) (hN : Tendsto N atTop atTop)
    (hlim : ∀ r : Fin q, Tendsto (fun i => windowResidueDensityRatio (S i) C (N i) q r)
      atTop (nhds v))
    (hmargin : 1 - v < ((C : ℝ) - 2) / (3 * ((C : ℝ) - 1))) :
    ∀ᶠ i in atTop, ∃ r : Fin q,
      ((((Finset.Icc (N i) ((C * N i) / 2)).filter (fun y => y % q = r)).card + 2) / 3) ≤
        ((((Finset.Icc (N i) ((C * N i) / 2)).filter (fun y => y % q = r)).filter (· ∈ S i))).card := by
  let r : Fin q := ⟨0, hq⟩
  have hH := window_residue_holeFraction_tendsto (by omega : 2 ≤ C) hq hN hlim r
  have hJ := window_half_opportunity_ratio_tendsto hC hq hN r
  have ht := (hJ.const_mul 2).sub (hH.const_mul 3)
  have hpos : 0 < 2 * (((C : ℝ) - 2) / (2 * ((C : ℝ) - 1))) - 3 * (1 - v) := by
    have hCne : (C : ℝ) - 1 ≠ 0 := by
      have hh : (3 : ℝ) ≤ C := by exact_mod_cast hC
      linarith
    have heq : 2 * (((C : ℝ) - 2) / (2 * ((C : ℝ) - 1))) =
        3 * (((C : ℝ) - 2) / (3 * ((C : ℝ) - 1))) := by field_simp
    rw [heq]
    linarith
  have hp := (tendsto_order.mp ht).1 0 hpos
  filter_upwards [hp, hN.eventually_ge_atTop 1] with i hi hNi
  have hIO : intervalResidueCount Positives (N i) (C * N i) q r ≠ 0 := by
    intro hz
    simp only [hz, Nat.cast_zero, div_zero, mul_zero, sub_zero] at hi
    exact (lt_irrefl 0) hi
  have hIOR : (0 : ℝ) < intervalResidueCount Positives (N i) (C * N i) q r := by
    exact_mod_cast Nat.pos_of_ne_zero hIO
  have hnum : (3 : ℝ) * intervalResidueCount (S i)ᶜ (N i) (C * N i) q r ≤
      2 * intervalResidueCount Positives (N i) ((C * N i) / 2) q r := by
    have heq : (2 : ℝ) * ((intervalResidueCount Positives (N i) ((C * N i) / 2) q r : ℝ) /
        (intervalResidueCount Positives (N i) (C * N i) q r : ℝ)) -
        3 * ((intervalResidueCount (S i)ᶜ (N i) (C * N i) q r : ℝ) /
          (intervalResidueCount Positives (N i) (C * N i) q r : ℝ)) =
        ((2 : ℝ) * intervalResidueCount Positives (N i) ((C * N i) / 2) q r -
          3 * intervalResidueCount (S i)ᶜ (N i) (C * N i) q r) /
          (intervalResidueCount Positives (N i) (C * N i) q r : ℝ) := by ring
    rw [heq] at hi
    have hh := (div_pos_iff_of_pos_right hIOR).mp hi
    linarith
  have hnat : 3 * intervalResidueCount (S i)ᶜ (N i) (C * N i) q r ≤
      2 * intervalResidueCount Positives (N i) ((C * N i) / 2) q r := by exact_mod_cast hnum
  have hsub : intervalResidueCount (S i)ᶜ (N i) ((C * N i) / 2) q r ≤
      intervalResidueCount (S i)ᶜ (N i) (C * N i) q r :=
    intervalCount_mono_bounds _ le_rfl (Nat.div_le_self _ _)
  have hsum := intervalResidueCount_add_compl (S i) hNi r.isLt (b := (C * N i) / 2)
  refine ⟨r, ?_⟩
  rw [← intervalResidueCount_positives_eq_filter hNi r.isLt,
    ← intervalResidueCount_eq_filter (S i) hNi r.isLt]
  omega

end
end Erdos197Density

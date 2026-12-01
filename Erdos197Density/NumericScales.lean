import Erdos197Density.IntervalRowLimits

namespace Erdos197Density

open Filter
open scoped Topology

/-- Division of a natural endpoint changes its normalized value only by a vanishing remainder. -/
theorem scaled_nat_div_tendsto {N A : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (p : ℕ) (hp : 0 < p) {v : ℝ}
    (hA : Tendsto (fun i => (A i : ℝ) / N i) atTop (nhds v)) :
    Tendsto (fun i => (p : ℝ) * ((A i / p : ℕ) : ℝ) / N i) atTop (nhds v) := by
  have hNR : Tendsto (fun i => (N i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hmod : Tendsto (fun i => ((A i % p : ℕ) : ℝ) / N i) atTop (nhds 0) := by
    apply squeeze_zero (fun _ => by positivity) _ (hNR.const_div_atTop (p : ℝ))
    intro i
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (Nat.mod_lt (A i) hp).le
  have heq : ∀ i, (p : ℝ) * ((A i / p : ℕ) : ℝ) / N i =
      (A i : ℝ) / N i - ((A i % p : ℕ) : ℝ) / N i := by
    intro i
    have hh : (p : ℝ) * ((A i / p : ℕ) : ℝ) + ((A i % p : ℕ) : ℝ) = A i := by
      exact_mod_cast Nat.div_add_mod (A i) p
    have hd := congrArg (fun z : ℝ => z / N i) hh
    rw [add_div] at hd
    linarith
  simpa only [← heq, sub_zero] using hA.sub hmod

theorem window_length_scaled_tendsto {C : ℕ} (hC : 2 ≤ C)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun i => ((C * N i + 1 - N i : ℕ) : ℝ) / N i)
      atTop (nhds ((C : ℝ) - 1)) := by
  have hNR : Tendsto (fun i => (N i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have ht := (tendsto_const_nhds (x := (C : ℝ) - 1)).add (hNR.const_div_atTop (1 : ℝ))
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards [hN.eventually_gt_atTop 0] with i hi
  have hne : (N i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  rw [window_length_eq (by omega : 1 ≤ C), Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_sub (by omega : 1 ≤ C), Nat.cast_one]
  field_simp

theorem window_half_length_tendsto {C : ℕ} (hC : 3 ≤ C)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun i => (C * N i) / 2 + 1 - N i) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨start, hstart⟩ := eventually_atTop.mp (hN.eventually_ge_atTop (2 * B + 2))
  refine ⟨start, ?_⟩
  intro i hi
  have hlarge := hstart i hi
  have hmul := Nat.mul_le_mul_right (N i) hC
  have hrep := Nat.div_add_mod (C * N i) 2
  have hrem := Nat.mod_lt (C * N i) (by decide : 0 < 2)
  omega

theorem window_half_length_scaled_tendsto {C : ℕ} (hC : 2 ≤ C)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun i => (((C * N i) / 2 + 1 - N i : ℕ) : ℝ) / N i)
      atTop (nhds ((C : ℝ) / 2 - 1)) := by
  have hNR : Tendsto (fun i => (N i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hraw : Tendsto (fun i => ((C * N i : ℕ) : ℝ) / N i) atTop (nhds (C : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hN.eventually_gt_atTop 0] with i hi
    have hne : (N i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
    push_cast
    field_simp
  have hd := (scaled_nat_div_tendsto hN 2 (by decide) hraw).div_const 2
  have hdiv : Tendsto (fun i => (((C * N i) / 2 : ℕ) : ℝ) / N i) atTop (nhds ((C : ℝ) / 2)) := by
    convert hd using 1
    funext i
    ring
  have ht := ((hdiv.sub (tendsto_const_nhds (x := (1 : ℝ)))).add (hNR.const_div_atTop (1 : ℝ)))
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards [hN.eventually_gt_atTop 0] with i hi
  have hne : (N i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  have hmul := Nat.mul_le_mul_right (N i) hC
  have hbelow : N i ≤ (C * N i) / 2 + 1 := by
    have hh : N i ≤ (C * N i) / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
    omega
  rw [Nat.cast_sub hbelow, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem numeric_cut_mass_tendsto {C : ℕ} (hC : 3 ≤ C)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun i => 2 * (((C * N i) / 2 + 1 - N i : ℕ) : ℝ) /
      (3 * ((C * N i + 1 - N i : ℕ) : ℝ))) atTop
      (nhds (((C : ℝ) - 2) / (3 * ((C : ℝ) - 1)))) := by
  have hC' : 2 ≤ C := by omega
  have hCR : (1 : ℝ) < C := by exact_mod_cast (by omega : 1 < C)
  have ht := ((window_half_length_scaled_tendsto hC' hN).const_mul 2).div
    ((window_length_scaled_tendsto hC' hN).const_mul 3) (by nlinarith : 3 * ((C : ℝ) - 1) ≠ 0)
  have hlimit : 2 * ((C : ℝ) / 2 - 1) / (3 * ((C : ℝ) - 1)) =
      ((C : ℝ) - 2) / (3 * ((C : ℝ) - 1)) := by ring
  rw [hlimit] at ht
  apply ht.congr'
  filter_upwards [hN.eventually_gt_atTop 0] with i hi
  have hNne : (N i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  have hL : 0 < C * N i + 1 - N i := by rw [window_length_eq (by omega : 1 ≤ C)]; omega
  have hLne : ((C * N i + 1 - N i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  simp only [Pi.div_apply]
  field_simp

end Erdos197Density

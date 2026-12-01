import Erdos197Density.Stages

namespace Erdos197Density

open Filter
open scoped Topology

theorem boundaryWidth_pos {v : ℝ} (hv : 1 ≤ v) : 0 < boundaryWidth v := by
  have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hv
  unfold boundaryWidth
  positivity

theorem boundaryWidth_le_half {v : ℝ} (hv : 2 ≤ v) : boundaryWidth v ≤ v / 2 := by
  have hlog : 1 ≤ Real.logb 2 v := by
    have h := (Real.logb_le_logb (b := 2) (by norm_num) (by norm_num) (by linarith)).mpr hv
    simpa using h
  have hbase : 2 ≤ 1 + Real.logb 2 v := by linarith
  have hpow : (2 : ℝ) ^ 100 ≤ (1 + Real.logb 2 v) ^ 100 :=
    pow_le_pow_left₀ (by norm_num) hbase 100
  have hden : 2 ≤ (1 + Real.logb 2 v) ^ 100 := by norm_num at hpow ⊢; linarith
  unfold boundaryWidth
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

theorem boundaryWidth_le_quarter {v : ℝ} (hv : 2 ≤ v) : boundaryWidth v ≤ v / 4 := by
  have hlog : 1 ≤ Real.logb 2 v := by
    have h := (Real.logb_le_logb (b := 2) (by norm_num) (by norm_num) (by linarith)).mpr hv
    simpa using h
  have hbase : 2 ≤ 1 + Real.logb 2 v := by linarith
  have hpow : (2 : ℝ) ^ 100 ≤ (1 + Real.logb 2 v) ^ 100 :=
    pow_le_pow_left₀ (by norm_num) hbase 100
  have hden : 4 ≤ (1 + Real.logb 2 v) ^ 100 := by norm_num at hpow ⊢; linarith
  unfold boundaryWidth
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

theorem boundaryWidth_dyadic (k : ℕ) :
    boundaryWidth ((2 : ℝ) ^ k) = (2 : ℝ) ^ k / (1 + k) ^ 100 := by
  simp [boundaryWidth, Real.logb_pow]

theorem boundaryWidth_scaled_dyadic (c : ℝ) (hc : 0 < c) (k : ℕ) :
    boundaryWidth (c * (2 : ℝ) ^ k) =
      c * (2 : ℝ) ^ k / (1 + Real.logb 2 c + k) ^ 100 := by
  simp [boundaryWidth, Real.logb_mul (ne_of_gt hc) (by positivity : (2 : ℝ) ^ k ≠ 0),
    Real.logb_pow, add_assoc]

theorem boundaryWidth_doubling_ratio {v : ℝ} (hv : 1 ≤ v) :
    boundaryWidth (2 * v) / boundaryWidth v =
      2 * (1 - 1 / (2 + Real.logb 2 v)) ^ 100 := by
  have hv0 : v ≠ 0 := by linarith
  have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hv
  have hbase : 1 + Real.logb 2 v ≠ 0 := by linarith
  have hbase2 : 2 + Real.logb 2 v ≠ 0 := by linarith
  have hfrac : 1 - 1 / (2 + Real.logb 2 v) =
      (1 + Real.logb 2 v) / (2 + Real.logb 2 v) := by
    field_simp
    ring
  rw [hfrac, div_pow]
  unfold boundaryWidth
  rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hv0,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  have heq : 1 + (1 + Real.logb 2 v) = 2 + Real.logb 2 v := by ring
  rw [heq]
  field_simp

theorem boundaryWidth_doubling_tendsto :
    Tendsto (fun v : ℝ => boundaryWidth (2 * v) / boundaryWidth v) atTop (𝓝 2) := by
  have hlog : Tendsto (fun v : ℝ => 2 + Real.logb 2 v) atTop atTop :=
    tendsto_atTop_mono (fun _ => by linarith) (Real.tendsto_logb_atTop (by norm_num))
  have hlim := (tendsto_const_nhds.mul
    ((tendsto_const_nhds.sub (hlog.const_div_atTop 1)).pow 100) :
    Tendsto (fun v : ℝ => 2 * (1 - 1 / (2 + Real.logb 2 v)) ^ 100) atTop
      (𝓝 (2 * (1 - 0) ^ 100)))
  have heq : (fun v : ℝ => 2 * (1 - 1 / (2 + Real.logb 2 v)) ^ 100) =ᶠ[atTop]
      (fun v : ℝ => boundaryWidth (2 * v) / boundaryWidth v) :=
    eventually_atTop.mpr ⟨1, fun v hv => (boundaryWidth_doubling_ratio hv).symm⟩
  simpa only [sub_zero, one_pow, mul_one] using hlim.congr' heq

theorem boundaryWidth_eventually_doubling_le_three :
    ∀ᶠ v : ℝ in atTop, boundaryWidth (2 * v) ≤ 3 * boundaryWidth v := by
  have hratio := (tendsto_order.mp boundaryWidth_doubling_tendsto).2 3 (by norm_num)
  filter_upwards [hratio, Filter.eventually_ge_atTop (1 : ℝ)] with v hv hlarge
  exact ((div_lt_iff₀ (boundaryWidth_pos hlarge)).mp hv).le

theorem boundaryWidth_layer_bounds (k : ℕ) {v : ℝ}
    (hlo : (2 : ℝ) ^ k ≤ v) (hhi : v ≤ 4 * (2 : ℝ) ^ k) :
    (2 : ℝ) ^ k / (k + 3) ^ 100 ≤ boundaryWidth v ∧
      boundaryWidth v ≤ 4 * (2 : ℝ) ^ k / (k + 1) ^ 100 := by
  have hPpos : (0 : ℝ) < 2 ^ k := by positivity
  have hPone : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hv : 1 ≤ v := hPone.trans hlo
  have hvpos : 0 < v := by linarith
  have hloglo : (k : ℝ) ≤ Real.logb 2 v := by
    have h := (Real.logb_le_logb (b := 2) (by norm_num) hPpos hvpos).mpr hlo
    simpa [Real.logb_pow] using h
  have hloghi : Real.logb 2 v ≤ k + 2 := by
    have h := (Real.logb_le_logb (b := 2) (by norm_num) hvpos (by positivity)).mpr hhi
    have hfour : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow]
      norm_num
    simpa [Real.logb_mul (by norm_num : (4 : ℝ) ≠ 0) (ne_of_gt hPpos),
      Real.logb_pow, hfour, add_comm] using h
  have hbase : 0 < 1 + Real.logb 2 v := by linarith
  have hdenlo : (k + 1 : ℝ) ^ 100 ≤ (1 + Real.logb 2 v) ^ 100 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 100
  have hdenhi : (1 + Real.logb 2 v) ^ 100 ≤ (k + 3 : ℝ) ^ 100 :=
    pow_le_pow_left₀ hbase.le (by linarith) 100
  constructor
  · exact div_le_div₀ hvpos.le hlo (pow_pos hbase _) hdenhi
  · exact div_le_div₀ (by positivity) hhi (by positivity) hdenlo

private theorem boundaryWidth_hasDerivAt {v : ℝ} (hv : 1 < v) :
    HasDerivAt boundaryWidth
      (((1 + Real.logb 2 v) ^ 100 -
        v * (100 * (1 + Real.logb 2 v) ^ 99 * (v⁻¹ / Real.log 2))) /
        ((1 + Real.logb 2 v) ^ 100) ^ 2) v := by
  have hv0 : v ≠ 0 := by linarith
  have hbase : (1 + Real.logb 2 v) ^ 100 ≠ 0 := by
    have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hv.le
    positivity
  have hlog : HasDerivAt (fun x : ℝ => 1 + Real.logb 2 x) (v⁻¹ / Real.log 2) v := by
    simpa only [Real.logb] using
      ((Real.hasDerivAt_log hv0).div_const (Real.log 2)).const_add 1
  change HasDerivAt (fun x : ℝ => x / (1 + Real.logb 2 x) ^ 100) _ v
  convert (hasDerivAt_id v).div (hlog.pow 100) hbase using 1
  · funext x
    simp only [Pi.div_apply, Pi.pow_apply, id_eq]
  · simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, one_mul]

/-- The width increases on a fixed tail of the positive real axis. -/
theorem boundaryWidth_strictMonoOn :
    StrictMonoOn boundaryWidth (Set.Ici (Real.exp 100)) := by
  have hthreshold : 1 < Real.exp (100 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hderiv : ∀ v ∈ Set.Ici (Real.exp (100 : ℝ)), 0 < deriv boundaryWidth v := by
    intro v hv
    have hvg : 1 < v := hthreshold.trans_le hv
    have hv0 : v ≠ 0 := by linarith
    have hlogv : 100 ≤ Real.log v := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 100) hv
    have hbase : 0 < 1 + Real.logb 2 v := by
      have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hvg.le
      linarith
    have hdiff : 0 < 1 + Real.logb 2 v - 100 / Real.log 2 := by
      have hbound := div_le_div_of_nonneg_right hlogv hlogtwo.le
      change 100 / Real.log 2 ≤ Real.logb 2 v at hbound
      linarith
    have hcancel : v * (100 * (1 + Real.logb 2 v) ^ 99 * (v⁻¹ / Real.log 2)) =
        100 * (1 + Real.logb 2 v) ^ 99 / Real.log 2 := by
      field_simp
    have hnum : 0 < (1 + Real.logb 2 v) ^ 100 -
        v * (100 * (1 + Real.logb 2 v) ^ 99 * (v⁻¹ / Real.log 2)) := by
      rw [hcancel]
      have hfactor : (1 + Real.logb 2 v) ^ 100 -
          100 * (1 + Real.logb 2 v) ^ 99 / Real.log 2 =
          (1 + Real.logb 2 v) ^ 99 * (1 + Real.logb 2 v - 100 / Real.log 2) := by ring
      rw [hfactor]
      exact mul_pos (pow_pos hbase _) hdiff
    rw [(boundaryWidth_hasDerivAt hvg).deriv]
    exact div_pos hnum (by positivity)
  apply strictMonoOn_of_deriv_pos (convex_Ici (Real.exp 100))
  · intro v hv
    exact (boundaryWidth_hasDerivAt (hthreshold.trans_le hv)).continuousAt.continuousWithinAt
  · intro v hv
    exact hderiv v (interior_subset hv)

end Erdos197Density

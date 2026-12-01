import Erdos197Density.HeightGrowth
import Erdos197Density.Width

namespace Erdos197Density

open Filter
open scoped Topology

set_option maxRecDepth 4000 in
theorem stageLength_eq_clog (s : ℕ) :
    stageLength s = 1000 + Nat.clog 2 ((s + 2) ^ 240) := by
  unfold stageLength
  have hlog : 240 * Real.logb 2 (s + 2) = Real.logb 2 ((s + 2 : ℝ) ^ 240) := by
    rw [Real.logb_pow]
    norm_num
  rw [hlog]
  have hceil : ⌈Real.logb 2 ((s + 2 : ℝ) ^ 240)⌉₊ = Nat.clog 2 ((s + 2) ^ 240) := by
    have hcast := Nat.cast_pow (α := ℝ) (s + 2) 240
    rw [Nat.cast_add, Nat.cast_ofNat] at hcast
    rw [← hcast]
    exact Real.natCeil_logb_natCast 2 ((s + 2) ^ 240)
  exact congrArg (fun n : ℕ => 1000 + n) hceil

theorem stageLength_le (s : ℕ) : stageLength s ≤ 1240 * (s + 1) := by
  rw [stageLength_eq_clog]
  have hinput : s + 2 ≤ 2 ^ (s + 1) := by
    have := Nat.lt_two_pow_self (n := s + 1)
    omega
  have hclog : Nat.clog 2 ((s + 2) ^ 240) ≤ 240 * (s + 1) := by
    apply Nat.clog_le_of_le_pow
    calc
      (s + 2) ^ 240 ≤ (2 ^ (s + 1)) ^ 240 := Nat.pow_le_pow_left hinput 240
      _ = 2 ^ (240 * (s + 1)) := by rw [← pow_mul]; congr 1; omega
  omega

theorem stageExponent_le (s : ℕ) : stageExponent s ≤ 1240 * s ^ 2 := by
  induction s with
  | zero => simp [stageExponent]
  | succ s ih =>
    rw [stageExponent]
    have := stageLength_le s
    nlinarith

theorem stageRatio_lower (s : ℕ) : 2 ^ 1000 * (s + 2) ^ 240 ≤ 2 ^ stageLength s := by
  rw [stageLength_eq_clog, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) _)

theorem stageBoundary_succ (s : ℕ) :
    stageBoundary (s + 1) = stageBoundary s * 2 ^ stageLength s := by
  simp only [stageBoundary, stageExponent, pow_add]

theorem stageBoundary_gap (s : ℕ) : 16 * stageBoundary s ≤ stageBoundary (s + 1) := by
  have hlength := stageLength_ge s
  have hpow : 16 ≤ 2 ^ stageLength s := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ stageLength s)
    norm_num at h
    exact h
  rw [stageBoundary_succ]
  simpa only [mul_comm] using Nat.mul_le_mul_left (stageBoundary s) hpow

theorem stageBoundary_width_ratio (s : ℕ) :
    (stageBoundary s : ℝ) / boundaryWidth (stageBoundary (s + 1)) =
      (1 + (stageExponent (s + 1) : ℝ)) ^ 100 / (2 : ℝ) ^ stageLength s := by
  have hwidth : boundaryWidth (stageBoundary (s + 1)) =
      (stageBoundary (s + 1) : ℝ) / (1 + (stageExponent (s + 1) : ℝ)) ^ 100 := by
    simpa only [stageBoundary, Nat.cast_pow, Nat.cast_ofNat] using
      boundaryWidth_dyadic (stageExponent (s + 1))
  rw [hwidth, stageBoundary_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (stageBoundary s : ℝ) ≠ 0 := by
    unfold stageBoundary
    positivity
  field_simp

theorem stageBoundary_width_ratio_bound (s : ℕ) :
    (stageBoundary s : ℝ) / boundaryWidth (stageBoundary (s + 1)) ≤
      ((1241 : ℝ) ^ 100 / 2 ^ 1000) / (s + 2) ^ 40 := by
  rw [stageBoundary_width_ratio]
  have hs : (1 : ℝ) ≤ s + 2 := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have hExp : (stageExponent (s + 1) : ℝ) ≤ 1240 * (s + 1 : ℝ) ^ 2 := by
    exact_mod_cast stageExponent_le (s + 1)
  have hbase : 1 + (stageExponent (s + 1) : ℝ) ≤ 1241 * (s + 2 : ℝ) ^ 2 := by nlinarith
  have hnum : (1 + (stageExponent (s + 1) : ℝ)) ^ 100 ≤
      (1241 : ℝ) ^ 100 * (s + 2 : ℝ) ^ 200 := by
    calc
      _ ≤ (1241 * (s + 2 : ℝ) ^ 2) ^ 100 := pow_le_pow_left₀ (by positivity) hbase 100
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hden : (2 : ℝ) ^ 1000 * (s + 2 : ℝ) ^ 240 ≤ (2 : ℝ) ^ stageLength s := by
    exact_mod_cast stageRatio_lower s
  calc
    (1 + (stageExponent (s + 1) : ℝ)) ^ 100 / (2 : ℝ) ^ stageLength s ≤
        ((1241 : ℝ) ^ 100 * (s + 2 : ℝ) ^ 200) /
          ((2 : ℝ) ^ 1000 * (s + 2 : ℝ) ^ 240) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = ((1241 : ℝ) ^ 100 / 2 ^ 1000) / (s + 2) ^ 40 := by
      have heq : (s + 2 : ℝ) ^ 240 = (s + 2 : ℝ) ^ 200 * (s + 2 : ℝ) ^ 40 := by
        rw [← pow_add]
      rw [heq]
      field_simp

/-- An earlier stage endpoint is negligible compared with the next stage's boundary width. -/
theorem stageBoundary_div_next_width_tendsto :
    Tendsto (fun s : ℕ => (stageBoundary s : ℝ) / boundaryWidth (stageBoundary (s + 1)))
      atTop (𝓝 0) := by
  have hs : Tendsto (fun s : ℕ => (s : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop
  have hlim := ((tendsto_pow_atTop (by decide : 40 ≠ 0)).comp hs).const_div_atTop
    ((1241 : ℝ) ^ 100 / 2 ^ 1000)
  apply squeeze_zero (fun s => ?_) stageBoundary_width_ratio_bound hlim
  have hpos : (1 : ℝ) ≤ stageBoundary (s + 1) := by
    have hnat : 1 ≤ stageBoundary (s + 1) := Nat.one_le_two_pow
    exact_mod_cast hnat
  exact div_nonneg (Nat.cast_nonneg _) (boundaryWidth_pos hpos).le

theorem stageBoundary_strictMono : StrictMono stageBoundary :=
  (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).comp stageExponent_strictMono

theorem stageBoundary_tendsto :
    Tendsto (fun s : ℕ => (stageBoundary s : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro s
  exact_mod_cast stageBoundary_strictMono.le_apply (x := s)

/-- All later local widths absorb any fixed multiple of an earlier stage endpoint. -/
theorem stageBoundary_absorbed_by_width (C : ℝ) (hC : 0 < C) :
    ∀ᶠ s : ℕ in atTop, ∀ v : ℝ, (stageBoundary (s + 1) : ℝ) ≤ v →
      C * stageBoundary s < boundaryWidth v := by
  have hsmall : ∀ᶠ s : ℕ in atTop,
      (stageBoundary s : ℝ) / boundaryWidth (stageBoundary (s + 1)) < 1 / C :=
    (tendsto_order.mp stageBoundary_div_next_width_tendsto).2 _ (by positivity)
  have hnext : Tendsto (fun s : ℕ => (stageBoundary (s + 1) : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ stageBoundary_tendsto
    intro s
    exact_mod_cast stageBoundary_strictMono.monotone (Nat.le_succ s)
  have hlarge := hnext.eventually_ge_atTop (Real.exp 100)
  filter_upwards [hsmall, hlarge] with s hs htail
  intro v hv
  have hMone : (1 : ℝ) ≤ stageBoundary (s + 1) := by
    have hnat : 1 ≤ stageBoundary (s + 1) := Nat.one_le_two_pow
    exact_mod_cast hnat
  have hwidth := boundaryWidth_pos hMone
  have hless : C * stageBoundary s < boundaryWidth (stageBoundary (s + 1)) := by
    have h := (div_lt_div_iff₀ hwidth hC).mp hs
    simpa only [one_mul, mul_one, mul_comm] using h
  exact hless.trans_le (boundaryWidth_strictMonoOn.monotoneOn htail (htail.trans hv) hv)

theorem stageBoundary_absorbed_by_half_width (C : ℝ) (hC : 0 < C) :
    ∀ᶠ s : ℕ in atTop, ∀ v : ℝ, (stageBoundary (s + 1) : ℝ) / 2 ≤ v →
      C * stageBoundary s < boundaryWidth v := by
  have hnext : Tendsto (fun s : ℕ => (stageBoundary (s + 1) : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ stageBoundary_tendsto
    intro s
    exact_mod_cast stageBoundary_strictMono.monotone (Nat.le_succ s)
  have hhalf : Tendsto (fun s : ℕ => (stageBoundary (s + 1) : ℝ) / 2) atTop atTop :=
    hnext.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hwidth := hhalf.eventually boundaryWidth_eventually_doubling_le_three
  have hlarge := hhalf.eventually_ge_atTop (Real.exp 100)
  filter_upwards [stageBoundary_absorbed_by_width (3 * C) (by positivity), hwidth, hlarge]
    with s hsmall hdouble htail
  intro v hv
  have hbound := hsmall (stageBoundary (s + 1)) le_rfl
  have hdouble' : boundaryWidth (stageBoundary (s + 1)) ≤
      3 * boundaryWidth ((stageBoundary (s + 1) : ℝ) / 2) := by
    have heq : 2 * ((stageBoundary (s + 1) : ℝ) / 2) = stageBoundary (s + 1) := by ring
    simpa only [heq] using hdouble
  have hless : C * stageBoundary s < boundaryWidth ((stageBoundary (s + 1) : ℝ) / 2) := by linarith
  exact hless.trans_le (boundaryWidth_strictMonoOn.monotoneOn htail (htail.trans hv) hv)

theorem stageBoundary_absorbed_by_quarter_width (C : ℝ) (hC : 0 < C) :
    ∀ᶠ s : ℕ in atTop, ∀ v : ℝ, (stageBoundary (s + 1) : ℝ) / 4 ≤ v →
      C * stageBoundary s < boundaryWidth v := by
  have hnext : Tendsto (fun s : ℕ => (stageBoundary (s + 1) : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ stageBoundary_tendsto
    intro s
    exact_mod_cast stageBoundary_strictMono.monotone (Nat.le_succ s)
  have hquarter : Tendsto (fun s : ℕ => (stageBoundary (s + 1) : ℝ) / 4) atTop atTop :=
    hnext.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  have hwidth := hquarter.eventually boundaryWidth_eventually_doubling_le_three
  have hlarge := hquarter.eventually_ge_atTop (Real.exp 100)
  filter_upwards [stageBoundary_absorbed_by_half_width (3 * C) (by positivity), hwidth, hlarge]
    with s hsmall hdouble htail
  intro v hv
  have hbound := hsmall ((stageBoundary (s + 1) : ℝ) / 2) le_rfl
  have hdouble' : boundaryWidth ((stageBoundary (s + 1) : ℝ) / 2) ≤
      3 * boundaryWidth ((stageBoundary (s + 1) : ℝ) / 4) := by
    have heq : 2 * ((stageBoundary (s + 1) : ℝ) / 4) = (stageBoundary (s + 1) : ℝ) / 2 := by ring
    simpa only [heq] using hdouble
  have hless : C * stageBoundary s < boundaryWidth ((stageBoundary (s + 1) : ℝ) / 4) := by linarith
  exact hless.trans_le (boundaryWidth_strictMonoOn.monotoneOn htail (htail.trans hv) hv)

end Erdos197Density

import Erdos197Density.PhaseGrid

namespace Erdos197Density.PhaseGrid

/-- The relative separation scale of a denominator-`2^b` phase grid. -/
def separationScale (b : ℕ) : ℚ := 1 / (10000 * ((2 : ℚ) ^ b) ^ 2)

theorem separationScale_pos (b : ℕ) : 0 < separationScale b := by
  unfold separationScale
  positivity

private theorem grid_zero_of_abs_lt {x N : ℚ} (hN : 0 < N)
    (hx : ∃ z : ℤ, x * N = z) (hsmall : |x| < 1 / N) : x = 0 := by
  obtain ⟨z, hz⟩ := hx
  have habs : |(z : ℚ)| < 1 := by
    rw [← hz, abs_mul, abs_of_pos hN]
    exact (lt_div_iff₀ hN).mp hsmall
  have hzlo : (-1 : ℚ) < z := (abs_lt.mp habs).1
  have hzhi : (z : ℚ) < 1 := (abs_lt.mp habs).2
  have hz0 : z = 0 := by
    have hzlo' : (-1 : ℤ) < z := by exact_mod_cast hzlo
    have hzhi' : z < (1 : ℤ) := by exact_mod_cast hzhi
    omega
  rw [hz0, Int.cast_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_right (ne_of_gt hN)

private theorem divided_phase_integral {a : ℚ} {b M i : ℕ}
    (ha : ∃ z : ℤ, a * (2 : ℚ) ^ b = z) (hi : i ≤ M) :
    ∃ z : ℤ, (a / (2 : ℚ) ^ i) * (2 : ℚ) ^ (b + M) = z := by
  obtain ⟨z, hz⟩ := ha
  refine ⟨z * (2 : ℤ) ^ (M - i), ?_⟩
  have hpow : (2 : ℚ) ^ (b + M) = 2 ^ b * 2 ^ i * 2 ^ (M - i) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  calc
    a / (2 : ℚ) ^ i * 2 ^ (b + M) = (a * 2 ^ b) * 2 ^ (M - i) := by
      rw [hpow]
      field_simp
    _ = ((z * (2 : ℤ) ^ (M - i) : ℤ) : ℚ) := by rw [hz]; push_cast; rfl

private theorem scale_error_bounds (b : ℕ) {d : ℚ} (hd : d < 2) :
    separationScale b * d < 1 / 1000 ∧
      separationScale b * d < 1 / (4 * (2 : ℚ) ^ b) ∧
      separationScale b * d < 1 / (4 * ((2 : ℚ) ^ b) ^ 2) := by
  have hD : (1 : ℚ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  have hDpos : (0 : ℚ) < 2 ^ b := by positivity
  have hDsq : (1 : ℚ) ≤ ((2 : ℚ) ^ b) ^ 2 := one_le_pow₀ hD
  unfold separationScale
  simp only [one_div_mul_eq_div]
  refine ⟨?_, ?_, ?_⟩ <;> apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr <;>
    nlinarith

private theorem near_middle_exponent {A : Finset ℚ} {b j : ℕ}
    (hph : DyadicPhases A b) {x c d : ℚ} (hc : c ∈ A) (hd : d ∈ A) (hx : 0 ≤ x)
    (hnear : |x + d - 2 * (c / (2 : ℚ) ^ j)| ≤ separationScale b * d) :
    j ≤ 2 := by
  have hc' := hph c hc
  have hd' := hph d hd
  have herr := (scale_error_bounds b hd'.2.1).1
  have hupper := (le_abs_self (x + d - 2 * (c / (2 : ℚ) ^ j))).trans hnear
  by_contra hj
  have hj3 : 3 ≤ j := by omega
  have hp : (8 : ℚ) ≤ 2 ^ j := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hj3
    norm_num at this ⊢
    exact this
  have hy : c / (2 : ℚ) ^ j < 1 / 4 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  linarith

/-- A near-progression on normalized dyadic rays is constant or has exact doubled upper terms. -/
theorem normalized_near_ap {A : Finset ℚ} {b i j : ℕ}
    (hph : DyadicPhases A b) (hfree : APFree A)
    {a c d : ℚ} (ha : a ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hnear : |a / (2 : ℚ) ^ i + d - 2 * (c / (2 : ℚ) ^ j)| ≤ separationScale b * d) :
    (a / (2 : ℚ) ^ i = c / (2 : ℚ) ^ j ∧ c / (2 : ℚ) ^ j = d) ∨
      (d = 2 * (c / (2 : ℚ) ^ j) ∧ a / (2 : ℚ) ^ i < d / 128) := by
  have ha' := hph a ha
  have hc' := hph c hc
  have hd' := hph d hd
  have hxpos : 0 < a / (2 : ℚ) ^ i :=
    div_pos (lt_of_lt_of_le (by norm_num) ha'.1) (by positivity)
  have hDpos : (0 : ℚ) < 2 ^ b := by positivity
  have hD : (1 : ℚ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  have hj := near_middle_exponent hph hc hd hxpos.le hnear
  obtain ⟨nd, hnd⟩ := hd'.2.2
  by_cases hxsmall : a / (2 : ℚ) ^ i < 1 / (4 * (2 : ℚ) ^ b)
  · have hgrid : ∃ z : ℤ, (d - 2 * (c / (2 : ℚ) ^ j)) * (2 * (2 : ℚ) ^ b) = z := by
      obtain ⟨ny, hny⟩ := divided_phase_integral hc'.2.2 hj
      refine ⟨2 * nd - ny, ?_⟩
      have hpow : (2 : ℚ) ^ (b + 2) = 4 * 2 ^ b := by rw [pow_add]; norm_num; ring
      rw [hpow] at hny
      push_cast
      nlinarith
    have habs : |d - 2 * (c / (2 : ℚ) ^ j)| < 1 / (2 * (2 : ℚ) ^ b) := by
      have hbounds := abs_le.mp hnear
      have herr := (scale_error_bounds b hd'.2.1).2.1
      have htwo : 1 / (2 * (2 : ℚ) ^ b) = 2 * (1 / (4 * (2 : ℚ) ^ b)) := by
        field_simp
        norm_num
      apply abs_lt.mpr
      constructor <;> linarith
    have hequal : d = 2 * (c / (2 : ℚ) ^ j) := by
      have := grid_zero_of_abs_lt (by positivity) hgrid habs
      linarith
    right
    refine ⟨hequal, ?_⟩
    rw [hequal] at hnear
    have hnear' : a / (2 : ℚ) ^ i ≤ separationScale b * d := by
      have heq : a / (2 : ℚ) ^ i + 2 * (c / (2 : ℚ) ^ j) - 2 * (c / (2 : ℚ) ^ j) =
          a / (2 : ℚ) ^ i := by ring
      rw [heq, abs_of_pos hxpos] at hnear
      simpa only [← hequal] using hnear
    have heta : separationScale b < 1 / 128 := by
      unfold separationScale
      apply one_div_lt_one_div_of_lt (by norm_num : (0 : ℚ) < 128)
      nlinarith
    exact hnear'.trans_lt (by nlinarith)
  · have hi : i ≤ b + 2 := by
      have hlow : 1 / (4 * (2 : ℚ) ^ b) ≤ a / (2 : ℚ) ^ i := le_of_not_gt hxsmall
      have hpowi : (2 : ℚ) ^ i < 8 * 2 ^ b := by
        have hmul := (div_le_div_iff₀ (by positivity) (by positivity)).mp hlow
        nlinarith
      by_contra h
      have hbi : b + 3 ≤ i := by omega
      have hp := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hbi
      rw [pow_add] at hp
      norm_num at hp
      linarith
    have hgrid : ∃ z : ℤ, (a / (2 : ℚ) ^ i + d - 2 * (c / (2 : ℚ) ^ j)) *
        (4 * ((2 : ℚ) ^ b) ^ 2) = z := by
      obtain ⟨nx, hnx⟩ := divided_phase_integral ha'.2.2 hi
      obtain ⟨ny, hny⟩ := divided_phase_integral hc'.2.2 (show j ≤ b + 2 by omega)
      obtain ⟨nz, hnz⟩ := divided_phase_integral hd'.2.2 (show 0 ≤ b + 2 by omega)
      have hpow : (2 : ℚ) ^ (b + (b + 2)) = 4 * ((2 : ℚ) ^ b) ^ 2 := by
        rw [pow_add, pow_add]
        norm_num
        ring
      rw [hpow] at hnx hny hnz
      simp only [pow_zero, div_one] at hnz
      refine ⟨nx + nz - 2 * ny, ?_⟩
      push_cast
      nlinarith
    have hzero : a / (2 : ℚ) ^ i + d - 2 * (c / (2 : ℚ) ^ j) = 0 :=
      grid_zero_of_abs_lt (by positivity) hgrid
        (hnear.trans_lt (scale_error_bounds b hd'.2.1).2.2)
    have hj' : j < 2 := by
      by_contra h
      have heq : j = 2 := by omega
      rw [heq] at hzero
      norm_num at hzero
      linarith
    left
    apply hfree i j hj' a ha c hc d hd
    simpa only [mul_div_assoc] using sub_eq_zero.mp hzero

/-- Two boundaries sufficiently close to doubling are exact doubles. -/
theorem normalized_near_double {A : Finset ℚ} {b j : ℕ}
    (hph : DyadicPhases A b) {c d : ℚ} (hc : c ∈ A) (hd : d ∈ A)
    (hnear : |d - 2 * (c / (2 : ℚ) ^ j)| ≤ separationScale b * d) :
    d = 2 * (c / (2 : ℚ) ^ j) := by
  have hc' := hph c hc
  have hd' := hph d hd
  have hj := near_middle_exponent hph hc hd (le_refl (0 : ℚ)) (by simpa using hnear)
  obtain ⟨nd, hnd⟩ := hd'.2.2
  obtain ⟨ny, hny⟩ := divided_phase_integral hc'.2.2 hj
  have hpow : (2 : ℚ) ^ (b + 2) = 4 * 2 ^ b := by rw [pow_add]; norm_num; ring
  rw [hpow] at hny
  have hgrid : ∃ z : ℤ, (d - 2 * (c / (2 : ℚ) ^ j)) * (2 * (2 : ℚ) ^ b) = z := by
    refine ⟨2 * nd - ny, ?_⟩
    push_cast
    nlinarith
  have hDpos : (0 : ℚ) < 2 ^ b := by positivity
  have hsmall : |d - 2 * (c / (2 : ℚ) ^ j)| < 1 / (2 * (2 : ℚ) ^ b) := by
    have herr := (scale_error_bounds b hd'.2.1).2.1
    have hunit : 1 / (4 * (2 : ℚ) ^ b) < 1 / (2 * (2 : ℚ) ^ b) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      linarith
    exact hnear.trans_lt (herr.trans hunit)
  have := grid_zero_of_abs_lt (by positivity) hgrid hsmall
  linarith

theorem phase_exponent_le_of_le {a d : ℚ} {i k : ℕ}
    (ha : 1 ≤ a) (hd : d < 2) (h : a * (2 : ℚ) ^ i ≤ d * (2 : ℚ) ^ k) : i ≤ k := by
  by_contra hik
  have hki : k + 1 ≤ i := by omega
  have hp := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hki
  rw [pow_succ] at hp
  have hPi : (0 : ℚ) < 2 ^ i := by positivity
  have hPk : (0 : ℚ) < 2 ^ k := by positivity
  nlinarith

/-- Relative separation at arbitrary nonnegative dyadic heights. -/
theorem scaled_near_ap {A : Finset ℚ} {b : ℕ}
    (hph : DyadicPhases A b) (hfree : APFree A)
    {a c d : ℚ} (ha : a ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (i j k : ℕ)
    (hxy : a * (2 : ℚ) ^ i ≤ c * (2 : ℚ) ^ j)
    (hyz : c * (2 : ℚ) ^ j ≤ d * (2 : ℚ) ^ k)
    (hnear : |a * (2 : ℚ) ^ i + d * (2 : ℚ) ^ k - 2 * (c * (2 : ℚ) ^ j)| ≤
      separationScale b * (d * (2 : ℚ) ^ k)) :
    (a * (2 : ℚ) ^ i = c * (2 : ℚ) ^ j ∧ c * (2 : ℚ) ^ j = d * (2 : ℚ) ^ k) ∨
      (d * (2 : ℚ) ^ k = 2 * (c * (2 : ℚ) ^ j) ∧
        a * (2 : ℚ) ^ i < d * (2 : ℚ) ^ k / 128) := by
  have hik := phase_exponent_le_of_le (hph a ha).1 (hph d hd).2.1 (hxy.trans hyz)
  have hjk := phase_exponent_le_of_le (hph c hc).1 (hph d hd).2.1 hyz
  have hPk : (0 : ℚ) < 2 ^ k := by positivity
  have hnorm : a / (2 : ℚ) ^ (k - i) + d - 2 * (c / (2 : ℚ) ^ (k - j)) =
      (a * (2 : ℚ) ^ i + d * (2 : ℚ) ^ k - 2 * (c * (2 : ℚ) ^ j)) / 2 ^ k := by
    rw [← scale_phase hik, ← scale_phase hjk]
    field_simp
  have hnear' : |a / (2 : ℚ) ^ (k - i) + d - 2 * (c / (2 : ℚ) ^ (k - j))| ≤
      separationScale b * d := by
    rw [hnorm, abs_div, abs_of_pos hPk]
    apply (div_le_iff₀ hPk).mpr
    simpa only [mul_assoc] using hnear
  rcases normalized_near_ap hph hfree ha hc hd hnear' with ⟨h₁, h₂⟩ | ⟨hdouble, hsmall⟩
  · left
    rw [← scale_phase hik, ← scale_phase hjk] at h₁
    rw [← scale_phase hjk] at h₂
    exact ⟨(div_left_inj' (ne_of_gt hPk)).mp h₁, (div_eq_iff (ne_of_gt hPk)).mp h₂⟩
  · right
    rw [← scale_phase hjk] at hdouble
    have hdoubled := congrArg (fun q : ℚ => q * 2 ^ k) hdouble
    simp only [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hPk)] at hdoubled
    rw [← scale_phase hik] at hsmall
    refine ⟨hdoubled, ?_⟩
    have h := (div_lt_iff₀ hPk).mp hsmall
    simpa only [div_mul_eq_mul_div] using h

/-- Lemma grid's near-progression separation on the full dyadic rays. -/
theorem rays_near_ap {A : Finset ℚ} {b : ℕ} (hph : DyadicPhases A b) (hfree : APFree A)
    {u v w : ℚ} (hu : u ∈ rays A) (hv : v ∈ rays A) (hw : w ∈ rays A)
    (huv : u ≤ v) (hvw : v ≤ w)
    (hnear : |u + w - 2 * v| ≤ separationScale b * w) :
    (u = v ∧ v = w) ∨ (w = 2 * v ∧ u < w / 128) := by
  obtain ⟨a, ha, i, rfl⟩ := hu
  obtain ⟨c, hc, j, rfl⟩ := hv
  obtain ⟨d, hd, k, rfl⟩ := hw
  let n := max (-i) (max (-j) (-k))
  have hi : 0 ≤ i + n := by dsimp [n]; omega
  have hj : 0 ≤ j + n := by dsimp [n]; omega
  have hk : 0 ≤ k + n := by dsimp [n]; omega
  have hP : (0 : ℚ) < 2 ^ n := by positivity
  have huv' := mul_le_mul_of_nonneg_right huv hP.le
  have hvw' := mul_le_mul_of_nonneg_right hvw hP.le
  have hnear' := mul_le_mul_of_nonneg_right hnear hP.le
  have habs : |(a * (2 : ℚ) ^ i + d * (2 : ℚ) ^ k - 2 * (c * (2 : ℚ) ^ j)) * 2 ^ n| ≤
      separationScale b * (d * (2 : ℚ) ^ k) * 2 ^ n := by
    simpa only [abs_mul, abs_of_pos hP] using hnear'
  simp only [add_mul, sub_mul, mul_assoc] at habs
  rw [shift_zpow a i n hi, shift_zpow c j n hj] at huv'
  rw [shift_zpow c j n hj, shift_zpow d k n hk] at hvw'
  have habs' : |a * (2 : ℚ) ^ (i + n).toNat + d * (2 : ℚ) ^ (k + n).toNat -
      2 * (c * (2 : ℚ) ^ (j + n).toNat)| ≤
      separationScale b * (d * (2 : ℚ) ^ (k + n).toNat) := by
    simpa only [← mul_assoc, shift_zpow a i n hi, shift_zpow c j n hj,
      shift_zpow d k n hk] using habs
  have hsep := scaled_near_ap hph hfree ha hc hd _ _ _ huv' hvw' habs'
  rw [← shift_zpow a i n hi, ← shift_zpow c j n hj, ← shift_zpow d k n hk] at hsep
  rcases hsep with ⟨h₁, h₂⟩ | ⟨hdouble, hsmall⟩
  · exact Or.inl ⟨mul_right_cancel₀ (ne_of_gt hP) h₁, mul_right_cancel₀ (ne_of_gt hP) h₂⟩
  · right
    have hdouble' : d * (2 : ℚ) ^ k = 2 * (c * (2 : ℚ) ^ j) := by
      apply mul_right_cancel₀ (ne_of_gt hP)
      simpa only [mul_assoc] using hdouble
    refine ⟨hdouble', ?_⟩
    apply (mul_lt_mul_iff_left₀ hP).mp
    simpa only [div_mul_eq_mul_div] using hsmall

theorem scaled_near_double {A : Finset ℚ} {b : ℕ} (hph : DyadicPhases A b)
    {c d : ℚ} (hc : c ∈ A) (hd : d ∈ A) (j k : ℕ)
    (hyz : c * (2 : ℚ) ^ j ≤ d * (2 : ℚ) ^ k)
    (hnear : |d * (2 : ℚ) ^ k - 2 * (c * (2 : ℚ) ^ j)| ≤
      separationScale b * (d * (2 : ℚ) ^ k)) :
    d * (2 : ℚ) ^ k = 2 * (c * (2 : ℚ) ^ j) := by
  have hjk := phase_exponent_le_of_le (hph c hc).1 (hph d hd).2.1 hyz
  have hPk : (0 : ℚ) < 2 ^ k := by positivity
  have hnorm : d - 2 * (c / (2 : ℚ) ^ (k - j)) =
      (d * (2 : ℚ) ^ k - 2 * (c * (2 : ℚ) ^ j)) / 2 ^ k := by
    rw [← scale_phase hjk]
    field_simp
  have hnear' : |d - 2 * (c / (2 : ℚ) ^ (k - j))| ≤ separationScale b * d := by
    rw [hnorm, abs_div, abs_of_pos hPk]
    apply (div_le_iff₀ hPk).mpr
    simpa only [mul_assoc] using hnear
  have heq := normalized_near_double hph hc hd hnear'
  rw [← scale_phase hjk] at heq
  have h := congrArg (fun q : ℚ => q * 2 ^ k) heq
  simpa only [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hPk)] using h

theorem separationScale_lt_one (b : ℕ) : separationScale b < 1 := by
  have hD : (1 : ℚ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  unfold separationScale
  apply (div_lt_one (by positivity)).mpr
  nlinarith

/-- Lemma grid's two-boundary assertion on the full dyadic rays. -/
theorem rays_near_double {A : Finset ℚ} {b : ℕ} (hph : DyadicPhases A b)
    {v w : ℚ} (hv : v ∈ rays A) (hw : w ∈ rays A)
    (hnear : |w - 2 * v| ≤ separationScale b * w) : w = 2 * v := by
  obtain ⟨c, hc, j, rfl⟩ := hv
  obtain ⟨d, hd, k, rfl⟩ := hw
  have hwpos : 0 < d * (2 : ℚ) ^ k :=
    mul_pos (lt_of_lt_of_le (by norm_num) (hph d hd).1) (by positivity)
  have herr := mul_lt_mul_of_pos_right (separationScale_lt_one b) hwpos
  have hbound := (abs_le.mp hnear).1
  have hvw : c * (2 : ℚ) ^ j ≤ d * (2 : ℚ) ^ k := by nlinarith
  let n := max (-j) (-k)
  have hj : 0 ≤ j + n := by dsimp [n]; omega
  have hk : 0 ≤ k + n := by dsimp [n]; omega
  have hP : (0 : ℚ) < 2 ^ n := by positivity
  have hvw' := mul_le_mul_of_nonneg_right hvw hP.le
  have hnear' := mul_le_mul_of_nonneg_right hnear hP.le
  have habs : |(d * (2 : ℚ) ^ k - 2 * (c * (2 : ℚ) ^ j)) * 2 ^ n| ≤
      separationScale b * (d * (2 : ℚ) ^ k) * 2 ^ n := by
    simpa only [abs_mul, abs_of_pos hP] using hnear'
  simp only [sub_mul, mul_assoc] at habs
  rw [shift_zpow c j n hj, shift_zpow d k n hk] at hvw'
  have habs' : |d * (2 : ℚ) ^ (k + n).toNat - 2 * (c * (2 : ℚ) ^ (j + n).toNat)| ≤
      separationScale b * (d * (2 : ℚ) ^ (k + n).toNat) := by
    simpa only [← mul_assoc, shift_zpow c j n hj, shift_zpow d k n hk] using habs
  have hsep := scaled_near_double hph hc hd _ _ hvw' habs'
  rw [← shift_zpow c j n hj, ← shift_zpow d k n hk] at hsep
  apply mul_right_cancel₀ (ne_of_gt hP)
  simpa only [mul_assoc] using hsep

theorem rays_near_eq {A : Finset ℚ} {b : ℕ} (hph : DyadicPhases A b) (hfree : APFree A)
    {v w : ℚ} (hv : v ∈ rays A) (hw : w ∈ rays A) (hvw : v ≤ w)
    (hnear : |w - v| ≤ separationScale b * w) : v = w := by
  have hnear' : |v + w - 2 * v| ≤ separationScale b * w := by
    convert hnear using 1
    congr 1
    ring
  have hsep := rays_near_ap hph hfree hv hv hw le_rfl hvw hnear'
  rcases hsep with ⟨_, heq⟩ | ⟨hdouble, hsmall⟩
  · exact heq
  · have hwpos : 0 < w := by
      obtain ⟨a, ha, k, rfl⟩ := hw
      exact mul_pos (lt_of_lt_of_le (by norm_num) (hph a ha).1) (by positivity)
    linarith

/-- A polynomial denominator bound gives the required polynomial separation. -/
theorem separationScale_lower_bound {b m : ℕ} {C : ℚ}
    (hden : (2 : ℚ) ^ b ≤ C * (m : ℚ) ^ 11) :
    1 / (10000 * C ^ 2 * (m : ℚ) ^ 22) ≤ separationScale b := by
  unfold separationScale
  apply one_div_le_one_div_of_le (by positivity)
  calc
    10000 * ((2 : ℚ) ^ b) ^ 2 ≤ 10000 * (C * (m : ℚ) ^ 11) ^ 2 := by
      gcongr
    _ = 10000 * C ^ 2 * (m : ℚ) ^ 22 := by ring

end Erdos197Density.PhaseGrid

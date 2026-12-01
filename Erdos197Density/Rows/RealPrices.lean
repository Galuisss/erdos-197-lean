import Erdos197Density.Rows.IntervalPrices
import Erdos197Density.Rows.TailPrices
import Erdos197Density.DifferenceProfiles

/-! Actual finite-row prices over the real numbers. -/

namespace Erdos197Density.Rows

theorem integer_interval_affine_real {kind : ScoreKind} {gap length modulus n price low high : ℕ}
    (hgap : 0 < gap) (hlength : 0 < length) (hmodulus : 0 < modulus)
    (hlengthLow : n * modulus ≤ length) (hlengthHigh : length ≤ (n + 1) * modulus)
    (hlow : IntegerPriceBound kind gap n low price)
    (hhigh : IntegerPriceBound kind gap (n + 1) high price)
    (w : ℕ → Option Bool) (hw : RealizableRow length w) :
    (indexIntegerScore kind w length (modulus * gap) : ℝ) / (2 * length) ≤
      ((high : ℝ) - low) / 4 +
        (((n + 1 : ℕ) : ℝ) * low - (n : ℝ) * high) / (4 * gap) *
          (((modulus * gap : ℕ) : ℝ) / length) +
            (price : ℝ) / 4 * ((indexHoleCount w length : ℝ) / length) := by
  have h := (Rat.cast_le (K := ℝ)).mpr
    (integer_interval_affine hgap hlength hmodulus hlengthLow hlengthHigh hlow hhigh w hw)
  simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_ofNat] using h

theorem finite_single_interval_real {gap length modulus n price low high : ℕ}
    (hgap : 0 < gap) (hlength : 0 < length) (hmodulus : 0 < modulus)
    (hlengthLow : n * modulus ≤ length) (hlengthHigh : length ≤ (n + 1) * modulus)
    (hlow : IntegerPriceBound .single gap n low price)
    (hhigh : IntegerPriceBound .single gap (n + 1) high price)
    (w : Row length) (hw : RealizableRow length (extend w)) :
    (expectedDiscordance w (modulus * gap) : ℝ) / length ≤
      ((high : ℝ) - low) / 4 +
        (((n + 1 : ℕ) : ℝ) * low - (n : ℝ) * high) / (4 * gap) *
          (((modulus * gap : ℕ) : ℝ) / length) + (price : ℝ) / 4 * holeFraction w := by
  have h := integer_interval_affine_real hgap hlength hmodulus hlengthLow hlengthHigh hlow hhigh (extend w) hw
  rw [expectedDiscordance_eq_score w (by positivity)]
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, holeFraction,
    holeCount_eq_indexHoleCount, score_eq_indexScore]
  change (indexScore (extend w) length (modulus * gap) : ℝ) / (2 * length) ≤ _ at h
  convert h using 1 <;> push_cast <;> ring

theorem finite_joint_interval_real {gap length modulus n price low high : ℕ}
    (hgap : 0 < gap) (hlength : 0 < length) (hmodulus : 0 < modulus)
    (hlengthLow : n * modulus ≤ length) (hlengthHigh : length ≤ (n + 1) * modulus)
    (hlow : IntegerPriceBound .joint gap n low price)
    (hhigh : IntegerPriceBound .joint gap (n + 1) high price)
    (w : Row length) (hw : RealizableRow length (extend w)) :
    2 * ((expectedDiscordance w (modulus * gap) : ℝ) +
      2 * (expectedDiscordance w (2 * (modulus * gap)) : ℝ)) / length ≤
      ((high : ℝ) - low) / 4 +
        (((n + 1 : ℕ) : ℝ) * low - (n : ℝ) * high) / (4 * gap) *
          (((modulus * gap : ℕ) : ℝ) / length) + (price : ℝ) / 4 * holeFraction w := by
  have h := integer_interval_affine_real hgap hlength hmodulus hlengthLow hlengthHigh hlow hhigh (extend w) hw
  rw [expectedDiscordance_eq_score w (by positivity), expectedDiscordance_eq_score w (by positivity)]
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, holeFraction,
    holeCount_eq_indexHoleCount, score_eq_indexScore]
  simp only [indexIntegerScore, indexJointScore, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  convert h using 1 <;> push_cast <;> ring

theorem finite_single_tail_real {gap length modulus minimum : ℕ} {rate remainder charge : ℚ}
    (hgap : 0 < gap) (hlength : 0 < length) (hmodulus : 0 < modulus)
    (hminimum : gap ≤ minimum) (hsize : modulus * minimum ≤ length)
    (hprices : LongPriceBound gap minimum rate remainder charge)
    (w : Row length) (hw : RealizableRow length (extend w)) :
    (expectedDiscordance w (modulus * gap) : ℝ) / length ≤
      (rate : ℝ) + ((remainder : ℝ) / gap - rate) * (((modulus * gap : ℕ) : ℝ) / length) +
        (charge : ℝ) * holeFraction w := by
  have hq := single_tail_affine hgap hlength hmodulus hminimum hsize hprices (extend w) hw
  have hr : (indexScore (extend w) length (modulus * gap) : ℝ) / (2 * length) ≤
      (rate : ℝ) + ((remainder : ℝ) / gap - rate) * (((modulus * gap : ℕ) : ℝ) / length) +
        (charge : ℝ) * ((indexHoleCount (extend w) length : ℝ) / length) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hq
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
      Rat.cast_natCast, Rat.cast_ofNat] using h
  rw [expectedDiscordance_eq_score w (by positivity)]
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, holeFraction,
    holeCount_eq_indexHoleCount, score_eq_indexScore]
  convert hr using 1 <;> ring

theorem row_ratio_interval {length modulus gap n : ℕ} (hlength : 0 < length)
    (hgap : 0 < gap) (hn : 0 < n)
    (hlo : (gap : ℝ) / (n + 1) ≤ (((modulus * gap : ℕ) : ℝ) / length))
    (hhi : (((modulus * gap : ℕ) : ℝ) / length) ≤ (gap : ℝ) / n) :
    n * modulus ≤ length ∧ length ≤ (n + 1) * modulus := by
  have hM : (0 : ℝ) < length := by exact_mod_cast hlength
  have hq : (0 : ℝ) < gap := by exact_mod_cast hgap
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcrossLow := (div_le_div_iff₀ (by positivity : (0 : ℝ) < n + 1) hM).mp hlo
  have hcrossHigh := (div_le_div_iff₀ hM hnR).mp hhi
  push_cast at hcrossLow hcrossHigh
  have hlow : (n : ℝ) * modulus ≤ length := by
    apply (mul_le_mul_iff_right₀ hq).mp
    nlinarith only [hcrossHigh]
  have hhigh : (length : ℝ) ≤ (n + 1) * modulus := by
    apply (mul_le_mul_iff_right₀ hq).mp
    nlinarith only [hcrossLow]
  exact ⟨by exact_mod_cast hlow, by exact_mod_cast hhigh⟩

theorem row_ratio_upper {length modulus gap n : ℕ} (hlength : 0 < length)
    (hgap : 0 < gap) (hn : 0 < n)
    (hhi : (((modulus * gap : ℕ) : ℝ) / length) ≤ (gap : ℝ) / n) :
    n * modulus ≤ length := by
  have hM : (0 : ℝ) < length := by exact_mod_cast hlength
  have hq : (0 : ℝ) < gap := by exact_mod_cast hgap
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc := (div_le_div_iff₀ hM hnR).mp hhi
  push_cast at hc
  have hlow : (n : ℝ) * modulus ≤ length := by
    apply (mul_le_mul_iff_right₀ hq).mp
    nlinarith only [hc]
  exact_mod_cast hlow

theorem hole_charge_error {length : ℕ} (w : Row length) {budget error charge : ℝ}
    (herror : 0 ≤ error) (hcharge : 0 ≤ charge) (hcap : charge ≤ 256)
    (hholes : holeFraction w ≤ budget + error) :
    charge * holeFraction w ≤ charge * budget + 256 * error := by
  have h₁ := mul_le_mul_of_nonneg_left hholes hcharge
  have h₂ := mul_le_mul_of_nonneg_right hcap herror
  nlinarith

end Erdos197Density.Rows

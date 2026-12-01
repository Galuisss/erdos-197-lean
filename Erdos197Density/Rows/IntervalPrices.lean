import Erdos197Density.Rows.JointPrices

/-! Adjacent-row price interpolation on closed ratio intervals. -/

namespace Erdos197Density.Rows

open scoped BigOperators

theorem integer_residue_price_interval {kind : ScoreKind} {gap length modulus n price low high : ℕ}
    (hmodulus : 0 < modulus) (hlengthLow : n * modulus ≤ length)
    (hlengthHigh : length ≤ (n + 1) * modulus)
    (hlow : IntegerPriceBound kind gap n low price)
    (hhigh : IntegerPriceBound kind gap (n + 1) high price)
    (w : ℕ → Option Bool) (hw : RealizableRow length w) :
    2 * indexIntegerScore kind w length (modulus * gap) ≤
      ((n + 1) * modulus - length) * low + (length - n * modulus) * high +
        price * indexHoleCount w length := by
  by_cases hstrict : length < (n + 1) * modulus
  · have hdiv := Nat.div_eq_of_lt_le hlengthLow hstrict
    have hd := Nat.div_add_mod length modulus
    rw [hdiv] at hd
    rw [Nat.mul_comm modulus n] at hd
    have hrem := Nat.mod_lt length hmodulus
    have hb := integer_residue_price_adjacent hmodulus
      (by simpa only [hdiv] using hlow) (by simpa only [hdiv] using hhigh) w hw
    have he₀ : (n + 1) * modulus - length = modulus - length % modulus := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have he₁ : length - n * modulus = length % modulus := by
      omega
    simpa only [hdiv, he₀, he₁] using hb
  · have he : length = (n + 1) * modulus := by omega
    have hdiv : length / modulus = n + 1 := by rw [he, Nat.mul_div_cancel _ hmodulus]
    have hrem : length % modulus = 0 := by rw [he, Nat.mul_mod_left]
    have hp (residue : ℕ) (hr : residue < modulus) :
        IntegerPriceBound kind gap (residueLength length modulus residue) high price := by
      simpa only [residueLength_eq length modulus residue hmodulus hr, hdiv, hrem,
        Nat.not_lt_zero, ↓reduceIte, Nat.add_zero] using hhigh
    have hb := integer_residue_price_bound (fun _ => high) hmodulus hp w hw
    have he₀ : (n + 1) * modulus - length = 0 := by omega
    have he₁ : length - n * modulus = modulus := by
      rw [he, Nat.add_mul, Nat.one_mul]
      omega
    simpa only [hrem, Nat.sub_zero, Nat.zero_mul, Nat.add_zero, he₀, he₁, Nat.zero_add] using hb

theorem integer_interval_affine {kind : ScoreKind} {gap length modulus n price low high : ℕ}
    (hgap : 0 < gap) (hlength : 0 < length) (hmodulus : 0 < modulus)
    (hlengthLow : n * modulus ≤ length) (hlengthHigh : length ≤ (n + 1) * modulus)
    (hlow : IntegerPriceBound kind gap n low price)
    (hhigh : IntegerPriceBound kind gap (n + 1) high price)
    (w : ℕ → Option Bool) (hw : RealizableRow length w) :
    (indexIntegerScore kind w length (modulus * gap) : ℚ) / (2 * length) ≤
      ((high : ℚ) - low) / 4 +
        (((n + 1 : ℕ) : ℚ) * low - (n : ℚ) * high) / (4 * gap) *
          (((modulus * gap : ℕ) : ℚ) / length) +
            (price : ℚ) / 4 * ((indexHoleCount w length : ℚ) / length) := by
  have hn := integer_residue_price_interval hmodulus hlengthLow hlengthHigh hlow hhigh w hw
  have hq : (2 : ℚ) * indexIntegerScore kind w length (modulus * gap) ≤
      (((n + 1) * modulus - length : ℕ) : ℚ) * low +
        ((length - n * modulus : ℕ) : ℚ) * high + price * indexHoleCount w length := by
    exact_mod_cast hn
  have hlq : (0 : ℚ) < length := by exact_mod_cast hlength
  have hgq : (0 : ℚ) < gap := by exact_mod_cast hgap
  rw [Nat.cast_sub hlengthHigh, Nat.cast_sub hlengthLow] at hq
  have hden : (0 : ℚ) < 4 * length := by positivity
  have h := (div_le_div_iff_of_pos_right hden).mpr hq
  calc
    _ = ((2 : ℚ) * indexIntegerScore kind w length (modulus * gap)) / (4 * length) := by
      field_simp
      ring
    _ ≤ (((((n + 1) * modulus : ℕ) : ℚ) - length) * low +
      ((length : ℚ) - ((n * modulus : ℕ) : ℚ)) * high +
        price * indexHoleCount w length) / (4 * length) := h
    _ = _ := by
      push_cast
      field_simp
      ring

end Erdos197Density.Rows

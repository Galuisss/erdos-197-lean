import Erdos197Density.Rows.RandomOffset
import Erdos197Density.Rows.Residues
import Erdos197Density.DifferenceCounts

/-! Row prices, their integer rounding, and the affine bounds from residue classes. -/

namespace Erdos197Density.Rows

open scoped BigOperators

theorem quarter_price_round {gap length price : ℕ} (base charge : ℚ)
    (hcharge : 4 * charge ≤ price)
    (hbound : ∀ w, RealizableRow length w →
      (indexScore w length gap : ℚ) / 2 ≤ base + charge * indexHoleCount w length) :
    QuarterPriceBound gap length ⌊4 * base⌋.toNat price := by
  intro w hw
  have hb := hbound w hw
  have hh : (0 : ℚ) ≤ indexHoleCount w length := Nat.cast_nonneg _
  have hc := mul_le_mul_of_nonneg_right hcharge hh
  have hz : ((2 * indexScore w length gap : ℕ) : ℤ) -
      (price * indexHoleCount w length : ℕ) ≤ ⌊4 * base⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith
  have hf := Int.self_le_toNat ⌊4 * base⌋
  have hfin : ((2 * indexScore w length gap : ℕ) : ℤ) ≤
      (⌊4 * base⌋.toNat : ℤ) + (price * indexHoleCount w length : ℕ) := by omega
  exact_mod_cast hfin

theorem residue_price_bound {gap length modulus price : ℕ} (intercept : ℕ → ℕ)
    (hmodulus : 0 < modulus)
    (hprices : ∀ residue, residue < modulus →
      QuarterPriceBound gap (residueLength length modulus residue)
        (intercept (residueLength length modulus residue)) price)
    (w : ℕ → Option Bool) (hw : RealizableRow length w) :
    2 * indexScore w length (modulus * gap) ≤
      (modulus - length % modulus) * intercept (length / modulus) +
        (length % modulus) * intercept (length / modulus + 1) +
          price * indexHoleCount w length := by
  have hlocal (residue : ℕ) (hr : residue ∈ Finset.range modulus) :=
    hprices residue (Finset.mem_range.mp hr) _
      (hw.residue modulus residue hmodulus (Finset.mem_range.mp hr))
  have hsum := Finset.sum_le_sum hlocal
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← indexScore_residues w length modulus gap hmodulus,
    ← indexHoleCount_residues w length modulus hmodulus] at hsum
  have he := sum_residueLength_values intercept length modulus hmodulus
  simp only [nsmul_eq_mul, Nat.cast_id] at he
  rw [he] at hsum
  exact hsum

theorem residue_price_adjacent {gap length modulus price low high : ℕ}
    (hmodulus : 0 < modulus)
    (hlow : QuarterPriceBound gap (length / modulus) low price)
    (hhigh : QuarterPriceBound gap (length / modulus + 1) high price)
    (w : ℕ → Option Bool) (hw : RealizableRow length w) :
    2 * indexScore w length (modulus * gap) ≤
      (modulus - length % modulus) * low + (length % modulus) * high +
        price * indexHoleCount w length := by
  let intercept := fun size => if size = length / modulus then low else high
  have hprices (residue : ℕ) (hr : residue < modulus) :
      QuarterPriceBound gap (residueLength length modulus residue)
        (intercept (residueLength length modulus residue)) price := by
    rw [residueLength_eq length modulus residue hmodulus hr]
    split_ifs with hlong
    · simpa [intercept] using hhigh
    · simpa [intercept] using hlow
  simpa [intercept] using residue_price_bound intercept hmodulus hprices w hw

theorem single_residue_affine {gap length modulus price low high : ℕ}
    (hgap : 0 < gap) (hlength : 0 < length) (hmodulus : 0 < modulus)
    (hlow : QuarterPriceBound gap (length / modulus) low price)
    (hhigh : QuarterPriceBound gap (length / modulus + 1) high price)
    (w : ℕ → Option Bool) (hw : RealizableRow length w) :
    (indexScore w length (modulus * gap) : ℚ) / (2 * length) ≤
      ((high : ℚ) - low) / 4 +
        (((length / modulus + 1 : ℕ) : ℚ) * low - (length / modulus : ℕ) * high) /
          (4 * gap) * ((modulus * gap : ℕ) : ℚ) / length +
            (price : ℚ) / 4 * ((indexHoleCount w length : ℚ) / length) := by
  have hn := residue_price_adjacent hmodulus hlow hhigh w hw
  have hq : (2 : ℚ) * indexScore w length (modulus * gap) ≤
      ((modulus - length % modulus : ℕ) : ℚ) * low +
        (length % modulus : ℕ) * high + price * indexHoleCount w length := by exact_mod_cast hn
  have hrem := Nat.mod_lt length hmodulus
  have hdiv := Nat.div_add_mod length modulus
  have hdivq : (modulus : ℚ) * (length / modulus : ℕ) + ((length % modulus : ℕ) : ℚ) = length := by
    exact_mod_cast hdiv
  have hlq : (0 : ℚ) < length := by exact_mod_cast hlength
  have hgq : (0 : ℚ) < gap := by exact_mod_cast hgap
  rw [Nat.cast_sub hrem.le] at hq
  have hden : (0 : ℚ) < 4 * length := by positivity
  have h := (div_le_div_iff_of_pos_right hden).mpr hq
  calc
    _ = ((2 : ℚ) * indexScore w length (modulus * gap)) / (4 * length) := by
      field_simp
      ring
    _ ≤ (((modulus : ℚ) - ((length % modulus : ℕ) : ℚ)) * low +
      (length % modulus : ℕ) * high + price * indexHoleCount w length) / (4 * length) := h
    _ = _ := by
      push_cast
      field_simp
      linear_combination ((high : ℚ) - low) * hdivq

theorem expectedDiscordance_eq_score {length : ℕ} (w : Row length) {gap : ℕ} (hgap : 0 < gap) :
    expectedDiscordance w gap = (score w gap : ℚ) / 2 := by
  by_cases hlt : gap < length
  · simp [expectedDiscordance, hgap, hlt]
  · have hz : score w gap = 0 := by
      rw [score_eq_indexScore]
      simp [indexScore, show length - gap = 0 by omega]
    simp [expectedDiscordance, hlt, hz]

end Erdos197Density.Rows

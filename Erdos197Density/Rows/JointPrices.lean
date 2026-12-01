import Erdos197Density.Rows.AffinePrices

/-! The common integer price interface for single and coupled differences. -/

namespace Erdos197Density.Rows

open scoped BigOperators

def IntegerPriceBound (kind : ScoreKind) (gap length intercept price : ℕ) : Prop :=
  ∀ w, RealizableRow length w →
    2 * indexIntegerScore kind w length gap ≤ intercept + price * indexHoleCount w length

theorem integer_price_of_bounds {kind : ScoreKind} {gap length cap intercept price : ℕ}
    {upper : ℕ → ℕ} (hcheck : checkPrice upper cap intercept price = true)
    (hrows : ∀ holes, holes ≤ cap → BoundForRows kind gap length holes (upper holes))
    (htail : ∀ w, RealizableRow length w → cap < indexHoleCount w length →
      indexIntegerScore kind w length gap ≤ upper cap) :
    IntegerPriceBound kind gap length intercept price := by
  intro w hw
  exact price_bound hcheck hrows htail w hw

theorem integer_residue_price_bound {kind : ScoreKind} {gap length modulus price : ℕ}
    (intercept : ℕ → ℕ) (hmodulus : 0 < modulus)
    (hprices : ∀ residue, residue < modulus →
      IntegerPriceBound kind gap (residueLength length modulus residue)
        (intercept (residueLength length modulus residue)) price)
    (w : ℕ → Option Bool) (hw : RealizableRow length w) :
    2 * indexIntegerScore kind w length (modulus * gap) ≤
      (modulus - length % modulus) * intercept (length / modulus) +
        (length % modulus) * intercept (length / modulus + 1) +
          price * indexHoleCount w length := by
  have hlocal (residue : ℕ) (hr : residue ∈ Finset.range modulus) :=
    hprices residue (Finset.mem_range.mp hr) _
      (hw.residue modulus residue hmodulus (Finset.mem_range.mp hr))
  have hsum := Finset.sum_le_sum hlocal
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← indexIntegerScore_residues kind w length modulus gap hmodulus,
    ← indexHoleCount_residues w length modulus hmodulus] at hsum
  have he := sum_residueLength_values intercept length modulus hmodulus
  simp only [nsmul_eq_mul, Nat.cast_id] at he
  rw [he] at hsum
  exact hsum

theorem integer_residue_price_adjacent {kind : ScoreKind} {gap length modulus price low high : ℕ}
    (hmodulus : 0 < modulus)
    (hlow : IntegerPriceBound kind gap (length / modulus) low price)
    (hhigh : IntegerPriceBound kind gap (length / modulus + 1) high price)
    (w : ℕ → Option Bool) (hw : RealizableRow length w) :
    2 * indexIntegerScore kind w length (modulus * gap) ≤
      (modulus - length % modulus) * low + (length % modulus) * high +
        price * indexHoleCount w length := by
  let intercept := fun size => if size = length / modulus then low else high
  have hprices (residue : ℕ) (hr : residue < modulus) :
      IntegerPriceBound kind gap (residueLength length modulus residue)
        (intercept (residueLength length modulus residue)) price := by
    rw [residueLength_eq length modulus residue hmodulus hr]
    split_ifs with hlong
    · simpa [intercept] using hhigh
    · simpa [intercept] using hlow
  simpa [intercept] using integer_residue_price_bound intercept hmodulus hprices w hw

theorem integer_residue_affine {kind : ScoreKind} {gap length modulus price low high : ℕ}
    (hgap : 0 < gap) (hlength : 0 < length) (hmodulus : 0 < modulus)
    (hlow : IntegerPriceBound kind gap (length / modulus) low price)
    (hhigh : IntegerPriceBound kind gap (length / modulus + 1) high price)
    (w : ℕ → Option Bool) (hw : RealizableRow length w) :
    (indexIntegerScore kind w length (modulus * gap) : ℚ) / (2 * length) ≤
      ((high : ℚ) - low) / 4 +
        (((length / modulus + 1 : ℕ) : ℚ) * low - (length / modulus : ℕ) * high) /
          (4 * gap) * ((modulus * gap : ℕ) : ℚ) / length +
            (price : ℚ) / 4 * ((indexHoleCount w length : ℚ) / length) := by
  have hn := integer_residue_price_adjacent hmodulus hlow hhigh w hw
  have hq : (2 : ℚ) * indexIntegerScore kind w length (modulus * gap) ≤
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
    _ = ((2 : ℚ) * indexIntegerScore kind w length (modulus * gap)) / (4 * length) := by
      field_simp
      ring
    _ ≤ (((modulus : ℚ) - ((length % modulus : ℕ) : ℚ)) * low +
      (length % modulus : ℕ) * high + price * indexHoleCount w length) / (4 * length) := h
    _ = _ := by
      push_cast
      field_simp
      linear_combination ((high : ℚ) - low) * hdivq

theorem finite_joint_affine {length gap modulus price low high : ℕ}
    (hgap : 0 < gap) (hlength : 0 < length) (hmodulus : 0 < modulus)
    (hlow : IntegerPriceBound .joint gap (length / modulus) low price)
    (hhigh : IntegerPriceBound .joint gap (length / modulus + 1) high price)
    (w : Row length) (hw : RealizableRow length (extend w)) :
    2 * (expectedDiscordance w (modulus * gap) +
      2 * expectedDiscordance w (2 * (modulus * gap))) / (length : ℚ) ≤
        ((high : ℚ) - low) / 4 +
          (((length / modulus + 1 : ℕ) : ℚ) * low - (length / modulus : ℕ) * high) /
            (4 * gap) * ((modulus * gap : ℕ) : ℚ) / length +
              (price : ℚ) / 4 * ((holeCount w : ℚ) / length) := by
  have h := integer_residue_affine hgap hlength hmodulus hlow hhigh (extend w) hw
  rw [expectedDiscordance_eq_score w (by positivity),
    expectedDiscordance_eq_score w (by positivity), holeCount_eq_indexHoleCount]
  change (indexIntegerScore .joint (extend w) length (modulus * gap) : ℚ) / (2 * length) ≤ _ at h
  simp only [indexIntegerScore, indexJointScore, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [score_eq_indexScore, score_eq_indexScore]
  convert h using 1 <;> push_cast <;> ring

end Erdos197Density.Rows

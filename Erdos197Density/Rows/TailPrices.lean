import Erdos197Density.Rows.JointPrices

/-! Long-row prices after the arithmetic residue partition. -/

namespace Erdos197Density.Rows

open scoped BigOperators

def LongPriceBound (gap minimum : ℕ) (rate remainder charge : ℚ) : Prop :=
  ∀ length, minimum ≤ length → ∀ w, RealizableRow length w →
    (indexScore w length gap : ℚ) / 2 ≤
      rate * ((length : ℚ) - gap) + remainder + charge * indexHoleCount w length

theorem longPriceBound_of_quarter {gap width price : ℕ} (intercept : ℕ → ℕ)
    (hwidth : 0 < width)
    (hprices : ∀ j, 0 < j → j ≤ width → QuarterPriceBound gap (gap + j) (intercept j) price) :
    LongPriceBound gap (gap + width) (longRate intercept width)
      (longRemainder intercept width) (longCharge price width gap) := by
  intro length hlength w hw
  have hgap : gap ≤ length := by omega
  have he : gap + (length - gap) = length := by omega
  have h := single_long_row_price intercept hwidth (by omega : width ≤ length - gap) hprices w
    (by simpa only [he] using hw)
  rw [he, Nat.cast_sub hgap] at h
  exact h

theorem residue_long_price_bound {gap length modulus minimum : ℕ}
    {rate remainder charge : ℚ} (hmodulus : 0 < modulus) (hgap : gap ≤ minimum)
    (hlength : modulus * minimum ≤ length) (hprices : LongPriceBound gap minimum rate remainder charge)
    (w : ℕ → Option Bool) (hw : RealizableRow length w) :
    (indexScore w length (modulus * gap) : ℚ) / 2 ≤
      rate * ((length : ℚ) - modulus * gap) + modulus * remainder + charge * indexHoleCount w length := by
  have hfloor : minimum ≤ length / modulus := by
    apply (Nat.le_div_iff_mul_le hmodulus).mpr
    simpa only [Nat.mul_comm] using hlength
  have hrowLength (residue : ℕ) (hr : residue < modulus) :
      minimum ≤ residueLength length modulus residue := by
    rw [residueLength_eq length modulus residue hmodulus hr]
    omega
  have hlocal (residue : ℕ) (hr : residue ∈ Finset.range modulus) :=
    hprices _ (hrowLength residue (Finset.mem_range.mp hr)) _
      (hw.residue modulus residue hmodulus (Finset.mem_range.mp hr))
  have hsum := Finset.sum_le_sum hlocal
  have hscores : (∑ residue ∈ Finset.range modulus,
      (indexScore (fun i => w (residue + modulus * i)) (residueLength length modulus residue) gap : ℚ) / 2) =
        (indexScore w length (modulus * gap) : ℚ) / 2 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, ← indexScore_residues w length modulus gap hmodulus]
  have hholes : (∑ residue ∈ Finset.range modulus,
      (indexHoleCount (fun i => w (residue + modulus * i)) (residueLength length modulus residue) : ℚ)) =
        indexHoleCount w length := by
    rw [← Nat.cast_sum, ← indexHoleCount_residues w length modulus hmodulus]
  have hlengths : (∑ residue ∈ Finset.range modulus,
      (residueLength length modulus residue : ℚ)) = length := by
    rw [← Nat.cast_sum, residueLength_sum length modulus hmodulus]
  rw [hscores] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id, hlengths, hholes] at hsum
  exact hsum

theorem single_tail_affine {gap length modulus minimum : ℕ} {rate remainder charge : ℚ}
    (hgap : 0 < gap) (hlength : 0 < length) (hmodulus : 0 < modulus)
    (hminimum : gap ≤ minimum) (hsize : modulus * minimum ≤ length)
    (hprices : LongPriceBound gap minimum rate remainder charge)
    (w : ℕ → Option Bool) (hw : RealizableRow length w) :
    (indexScore w length (modulus * gap) : ℚ) / (2 * length) ≤
      rate + (remainder / gap - rate) * (((modulus * gap : ℕ) : ℚ) / length) +
        charge * ((indexHoleCount w length : ℚ) / length) := by
  have h := residue_long_price_bound hmodulus hminimum hsize hprices w hw
  have hlen : (0 : ℚ) < length := by exact_mod_cast hlength
  have hg : (0 : ℚ) < gap := by exact_mod_cast hgap
  have hd := (div_le_div_iff_of_pos_right hlen).mpr h
  calc
    _ = ((indexScore w length (modulus * gap) : ℚ) / 2) / length := by ring
    _ ≤ (rate * ((length : ℚ) - modulus * gap) + modulus * remainder +
      charge * indexHoleCount w length) / length := hd
    _ = _ := by
      push_cast
      field_simp
      ring

end Erdos197Density.Rows

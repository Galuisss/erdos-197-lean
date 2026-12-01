import Erdos197Density.Rows.JointPrices
import Erdos197Density.Rows.Unrestricted

/-! Integer checkers for initial prices, monotonicity, and sliding refinements. -/

namespace Erdos197Density.Rows

open scoped BigOperators

def checkInitialPrice (table : RowBoundTable) (generic : ScoreKind → ℕ → ℕ → ℕ)
    (kind : ScoreKind) (gap length cap intercept price : ℕ) : Bool :=
  (List.range (cap + 1)).all (fun holes => decide
    (2 * generic kind gap length ≤ intercept + price * holes ∨
      2 * table kind gap length holes ≤ intercept + price * holes)) &&
    decide (cap = length ∨ 2 * generic kind gap length ≤ intercept + price * cap)

theorem checkInitialPrice_sound {table : RowBoundTable} {generic : ScoreKind → ℕ → ℕ → ℕ}
    {kind : ScoreKind} {gap length cap intercept price : ℕ}
    (hcheck : checkInitialPrice table generic kind gap length cap intercept price = true)
    (hgeneric : ∀ holes, BoundForRows kind gap length holes (generic kind gap length))
    (hrows : ∀ holes, holes ≤ cap →
      intercept + price * holes < 2 * generic kind gap length →
        BoundForRows kind gap length holes (table kind gap length holes)) :
    IntegerPriceBound kind gap length intercept price := by
  obtain ⟨hc, ht⟩ := Bool.and_eq_true_iff.mp hcheck
  have htail : cap = length ∨ 2 * generic kind gap length ≤ intercept + price * cap :=
    of_decide_eq_true ht
  intro w hw
  let holes := indexHoleCount w length
  change 2 * indexIntegerScore kind w length gap ≤ intercept + price * holes
  have hg := hgeneric holes w hw rfl
  by_cases hh : holes ≤ cap
  · have hr := of_decide_eq_true (List.all_eq_true.mp hc holes (List.mem_range.mpr (by omega)))
    rcases hr with hr | hr
    · omega
    · by_cases hfits : 2 * generic kind gap length ≤ intercept + price * holes
      · omega
      · have hb := hrows holes hh (by omega) w hw rfl
        omega
  · rcases htail with he | he
    · have hn := indexHoleCount_le_length w length
      omega
    · have hp := Nat.mul_le_mul_left price (by omega : cap ≤ holes)
      omega

theorem integer_price_weaken {kind : ScoreKind} {gap length intercept oldIntercept price oldPrice : ℕ}
    (hbound : IntegerPriceBound kind gap length oldIntercept oldPrice)
    (hi : oldIntercept ≤ intercept) (hp : oldPrice ≤ price) :
    IntegerPriceBound kind gap length intercept price := by
  intro w hw
  exact (hbound w hw).trans (Nat.add_le_add hi (Nat.mul_le_mul_right _ hp))

def slidingIntercept (intercept : ℕ → ℕ) (width starts : ℕ) : ℕ :=
  ((starts - width + 1) * intercept width +
    2 * (∑ j ∈ Finset.range (width - 1), intercept (j + 1))) / width

theorem sliding_integer_price_valid {gap length width inputPrice price intercept : ℕ}
    (previous : ℕ → ℕ) (hwidth : 0 < width) (hsize : gap + width ≤ length)
    (hprevious : ∀ j, 0 < j → j ≤ width →
      IntegerPriceBound .single gap (gap + j) (previous j) inputPrice)
    (hcharge : inputPrice * (width + gap) ≤ price * width)
    (hintercept : slidingIntercept previous width (length - gap) ≤ intercept) :
    IntegerPriceBound .single gap length intercept price := by
  intro w hw
  have he : gap + (length - gap) = length := by omega
  have hp := sliding_price_bound previous hwidth (by omega : width ≤ length - gap) hprevious w
    (by simpa only [he] using hw)
  rw [he] at hp
  let numerator := (length - gap - width + 1) * previous width +
    2 * (∑ j ∈ Finset.range (width - 1), previous (j + 1))
  let holes := indexHoleCount w length
  have hmul : (2 * indexScore w length gap) * width ≤ numerator + width * (price * holes) := by
    calc
      _ = 2 * width * indexScore w length gap := by ring
      _ ≤ numerator + inputPrice * (width + gap) * holes := hp
      _ ≤ numerator + (price * width) * holes :=
        Nat.add_le_add_left (Nat.mul_le_mul_right holes hcharge) numerator
      _ = _ := by ring
  have hd := (Nat.le_div_iff_mul_le hwidth).mpr hmul
  rw [Nat.add_mul_div_left _ _ hwidth] at hd
  have hi : numerator / width ≤ intercept := hintercept
  exact hd.trans (Nat.add_le_add_right hi _)

end Erdos197Density.Rows

import Erdos197Density.Rows.Prices

/-! Finite sliding-window sums underlying the random-offset row prices. -/

namespace Erdos197Density.Rows

open scoped BigOperators

def blockStart (width index : ℕ) : ℕ := index + 1 - width

def blockStop (size index : ℕ) : ℕ := min size (index + 1)

theorem blockStart_le_stop (size width index : ℕ) (hwidth : 0 < width)
    (hindex : index < size + width - 1) :
    blockStart width index ≤ blockStop size index := by
  unfold blockStart blockStop
  omega

theorem block_point_indices (size width point : ℕ) (hwidth : 0 < width)
    (hpoint : point < size) :
    ((Finset.range (size + width - 1)).filter fun index =>
      blockStart width index ≤ point ∧ point < blockStop size index) =
        Finset.Ico point (point + width) := by
  ext index
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
    blockStart, blockStop, lt_min_iff]
  omega

theorem sum_Ico_as_range {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (start stop size : ℕ) (hstop : stop ≤ size) :
    (∑ point ∈ Finset.Ico start stop, f point) =
      ∑ point ∈ Finset.range size, if start ≤ point ∧ point < stop then f point else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext point
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

theorem sliding_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (size width : ℕ) (hwidth : 0 < width) :
    (∑ index ∈ Finset.range (size + width - 1),
      ∑ point ∈ Finset.Ico (blockStart width index) (blockStop size index), f point) =
        width • (∑ point ∈ Finset.range size, f point) := by
  have hr (index : ℕ) := sum_Ico_as_range f (blockStart width index)
    (blockStop size index) size (min_le_left _ _)
  simp_rw [hr]
  rw [Finset.sum_comm]
  calc
    _ = ∑ point ∈ Finset.range size, width • f point := by
      apply Finset.sum_congr rfl
      intro point hp
      rw [← Finset.sum_filter, block_point_indices size width point hwidth (Finset.mem_range.mp hp)]
      simp
    _ = _ := Finset.smul_sum.symm

theorem expanded_block_point_count (size width gap point : ℕ) (hwidth : 0 < width) :
    (((Finset.range (size + width - 1)).filter fun index =>
      blockStart width index ≤ point ∧ point < gap + blockStop size index).card) ≤ width + gap := by
  have hsubset : ((Finset.range (size + width - 1)).filter fun index =>
      blockStart width index ≤ point ∧ point < gap + blockStop size index) ⊆
        Finset.Ico (point - gap) (point + width) := by
    intro index hi
    have hi' := (Finset.mem_filter.mp hi).2
    simp only [blockStart, blockStop] at hi'
    simp only [Finset.mem_Ico]
    have hmin := min_le_right size (index + 1)
    omega
  have hcard := Finset.card_le_card hsubset
  simp only [Nat.card_Ico] at hcard
  omega

theorem expanded_sliding_sum (f : ℕ → ℕ) (size width gap : ℕ) (hwidth : 0 < width) :
    (∑ index ∈ Finset.range (size + width - 1),
      ∑ point ∈ Finset.Ico (blockStart width index) (gap + blockStop size index), f point) ≤
        (width + gap) * (∑ point ∈ Finset.range (gap + size), f point) := by
  have hr (index : ℕ) := sum_Ico_as_range f (blockStart width index)
    (gap + blockStop size index) (gap + size) (Nat.add_le_add_left (min_le_left _ _) gap)
  simp_rw [hr]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro point _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact Nat.mul_le_mul_right (f point) (expanded_block_point_count size width gap point hwidth)

theorem indexScore_block (w : ℕ → Option Bool) (size width gap index : ℕ)
    :
    indexScore (fun i => w (blockStart width index + i))
      (gap + (blockStop size index - blockStart width index)) gap =
        ∑ point ∈ Finset.Ico (blockStart width index) (blockStop size index),
          pairScore (w point) (w (point + gap)) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [indexScore, Nat.add_sub_cancel_left, Nat.add_assoc]

theorem indexHoleCount_block (w : ℕ → Option Bool) (size width gap index : ℕ)
    (hwidth : 0 < width) (hindex : index < size + width - 1) :
    indexHoleCount (fun i => w (blockStart width index + i))
      (gap + (blockStop size index - blockStart width index)) =
        ∑ point ∈ Finset.Ico (blockStart width index) (gap + blockStop size index),
          if w point = none then 1 else 0 := by
  have hle := blockStart_le_stop size width index hwidth hindex
  rw [Finset.sum_Ico_eq_sum_range]
  have he : gap + blockStop size index - blockStart width index =
      gap + (blockStop size index - blockStart width index) := by omega
  simp only [indexHoleCount, he]

theorem sliding_score_sum (w : ℕ → Option Bool) (size width gap : ℕ) (hwidth : 0 < width) :
    (∑ index ∈ Finset.range (size + width - 1),
      indexScore (fun i => w (blockStart width index + i))
        (gap + (blockStop size index - blockStart width index)) gap) =
          width * indexScore w (gap + size) gap := by
  have he := sliding_sum (fun point => pairScore (w point) (w (point + gap))) size width hwidth
  calc
    _ = ∑ index ∈ Finset.range (size + width - 1),
      ∑ point ∈ Finset.Ico (blockStart width index) (blockStop size index),
        pairScore (w point) (w (point + gap)) := by
      apply Finset.sum_congr rfl
      intro index _
      exact indexScore_block w size width gap index
    _ = _ := by simpa [indexScore] using he

theorem sliding_hole_sum (w : ℕ → Option Bool) (size width gap : ℕ) (hwidth : 0 < width) :
    (∑ index ∈ Finset.range (size + width - 1),
      indexHoleCount (fun i => w (blockStart width index + i))
        (gap + (blockStop size index - blockStart width index))) ≤
          (width + gap) * indexHoleCount w (gap + size) := by
  have he := expanded_sliding_sum (fun point => if w point = none then 1 else 0)
    size width gap hwidth
  change _ ≤ (width + gap) * indexHoleCount w (gap + size) at he
  apply le_trans _ he
  apply Finset.sum_le_sum
  intro index hi
  exact (indexHoleCount_block w size width gap index hwidth (Finset.mem_range.mp hi)).le

theorem sliding_length_sum {M : Type*} [AddCommMonoid M] (intercept : ℕ → M)
    (size width : ℕ) (hwidth : 0 < width) (hsize : width ≤ size) :
    (∑ index ∈ Finset.range (size + width - 1),
      intercept (blockStop size index - blockStart width index)) =
        (size - width + 1) • intercept width +
          2 • (∑ j ∈ Finset.range (width - 1), intercept (j + 1)) := by
  let term := fun index => intercept (blockStop size index - blockStart width index)
  have htotal : size + width - 1 = (width - 1) + ((size - width + 1) + (width - 1)) := by omega
  change (∑ index ∈ Finset.range (size + width - 1), term index) = _
  rw [htotal, Finset.sum_range_add, Finset.sum_range_add]
  have hleft : (∑ index ∈ Finset.range (width - 1), term index) =
      ∑ j ∈ Finset.range (width - 1), intercept (j + 1) := by
    apply Finset.sum_congr rfl
    intro index hi
    have hi' := Finset.mem_range.mp hi
    change intercept _ = intercept _
    apply congrArg intercept
    dsimp [blockStop, blockStart]
    omega
  have hmiddle : (∑ index ∈ Finset.range (size - width + 1), term (width - 1 + index)) =
      (size - width + 1) • intercept width := by
    calc
      _ = ∑ _index ∈ Finset.range (size - width + 1), intercept width := by
        apply Finset.sum_congr rfl
        intro index hi
        have hi' := Finset.mem_range.mp hi
        change intercept _ = intercept _
        apply congrArg intercept
        dsimp [blockStop, blockStart]
        omega
      _ = _ := by simp
  have hright : (∑ index ∈ Finset.range (width - 1),
      term (width - 1 + (size - width + 1 + index))) =
        ∑ j ∈ Finset.range (width - 1), intercept (j + 1) := by
    calc
      _ = ∑ index ∈ Finset.range (width - 1), intercept (width - 1 - 1 - index + 1) := by
        apply Finset.sum_congr rfl
        intro index hi
        have hi' := Finset.mem_range.mp hi
        change intercept _ = intercept _
        apply congrArg intercept
        dsimp [blockStop, blockStart]
        omega
      _ = _ := Finset.sum_range_reflect (fun index => intercept (index + 1)) (width - 1)
  rw [hleft, hmiddle, hright]
  simp only [two_smul]
  ac_rfl

def QuarterPriceBound (gap length intercept price : ℕ) : Prop :=
  ∀ w, RealizableRow length w →
    2 * indexScore w length gap ≤ intercept + price * indexHoleCount w length

theorem price_bound_quarter {gap length cap intercept price : ℕ} {upper : ℕ → ℕ}
    (hcheck : checkPrice upper cap intercept price = true)
    (hrows : ∀ holes, holes ≤ cap → BoundForRows .single gap length holes (upper holes))
    (htail : ∀ w, RealizableRow length w → cap < indexHoleCount w length →
      indexIntegerScore .single w length gap ≤ upper cap) :
    QuarterPriceBound gap length intercept price := by
  intro w hw
  exact price_bound hcheck hrows htail w hw

theorem sliding_price_bound {gap size width price : ℕ} (intercept : ℕ → ℕ)
    (hwidth : 0 < width) (hsize : width ≤ size)
    (hprices : ∀ j, 0 < j → j ≤ width → QuarterPriceBound gap (gap + j) (intercept j) price)
    (w : ℕ → Option Bool) (hw : RealizableRow (gap + size) w) :
    2 * width * indexScore w (gap + size) gap ≤
      (size - width + 1) * intercept width +
        2 * (∑ j ∈ Finset.range (width - 1), intercept (j + 1)) +
          price * (width + gap) * indexHoleCount w (gap + size) := by
  let rowLength := fun index => blockStop size index - blockStart width index
  have hlocal (index : ℕ) (hi : index < size + width - 1) :
      2 * indexScore (fun i => w (blockStart width index + i)) (gap + rowLength index) gap ≤
        intercept (rowLength index) + price *
          indexHoleCount (fun i => w (blockStart width index + i)) (gap + rowLength index) := by
    have hlen : 0 < rowLength index ∧ rowLength index ≤ width := by
      dsimp [rowLength, blockStart, blockStop]
      omega
    apply hprices _ hlen.1 hlen.2
    apply hw.drop
    have hle := blockStart_le_stop size width index hwidth hi
    have hstop := min_le_left size (index + 1)
    change blockStart width index + (gap + (blockStop size index - blockStart width index)) ≤ gap + size
    change blockStop size index ≤ size at hstop
    omega
  have hsum := Finset.sum_le_sum (fun index hi => hlocal index (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  change 2 * (∑ index ∈ Finset.range (size + width - 1),
    indexScore (fun i => w (blockStart width index + i))
      (gap + (blockStop size index - blockStart width index)) gap) ≤ _ at hsum
  rw [sliding_score_sum w size width gap hwidth] at hsum
  have hholes := sliding_hole_sum w size width gap hwidth
  have hlengths := sliding_length_sum intercept size width hwidth hsize
  simp only [nsmul_eq_mul, Nat.cast_id] at hlengths
  change (∑ index ∈ Finset.range (size + width - 1), intercept (rowLength index)) = _ at hlengths
  rw [hlengths] at hsum
  have hcharge := Nat.mul_le_mul_left price hholes
  calc
    _ = 2 * (width * indexScore w (gap + size) gap) := by ring
    _ ≤ _ := hsum.trans (Nat.add_le_add_left hcharge _)
    _ = _ := by ring

def longRate (intercept : ℕ → ℕ) (width : ℕ) : ℚ :=
  (intercept width : ℚ) / (4 * width)

def longRemainder (intercept : ℕ → ℕ) (width : ℕ) : ℚ :=
  (2 * (∑ j ∈ Finset.range (width - 1), (intercept (j + 1) : ℚ)) -
    ((width : ℚ) - 1) * intercept width) / (4 * width)

def longCharge (price width gap : ℕ) : ℚ :=
  (price : ℚ) * (width + gap) / (4 * width)

theorem single_long_row_price {gap size width price : ℕ} (intercept : ℕ → ℕ)
    (hwidth : 0 < width) (hsize : width ≤ size)
    (hprices : ∀ j, 0 < j → j ≤ width → QuarterPriceBound gap (gap + j) (intercept j) price)
    (w : ℕ → Option Bool) (hw : RealizableRow (gap + size) w) :
    (indexScore w (gap + size) gap : ℚ) / 2 ≤
      longRate intercept width * size + longRemainder intercept width +
        longCharge price width gap * indexHoleCount w (gap + size) := by
  have hn := sliding_price_bound intercept hwidth hsize hprices w hw
  have hq : (2 : ℚ) * width * indexScore w (gap + size) gap ≤
      ((size - width + 1 : ℕ) : ℚ) * intercept width +
        2 * (∑ j ∈ Finset.range (width - 1), (intercept (j + 1) : ℚ)) +
          price * (width + gap) * indexHoleCount w (gap + size) := by
    exact_mod_cast hn
  have hwq : (0 : ℚ) < width := by exact_mod_cast hwidth
  have hden : (0 : ℚ) < 4 * width := by positivity
  have hcast : ((size - width + 1 : ℕ) : ℚ) = (size : ℚ) - width + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hsize, Nat.cast_one]
  rw [hcast] at hq
  calc
    _ = ((2 : ℚ) * width * indexScore w (gap + size) gap) / (4 * width) := by
      field_simp
      ring
    _ ≤ (((size : ℚ) - width + 1) * intercept width +
      2 * (∑ j ∈ Finset.range (width - 1), (intercept (j + 1) : ℚ)) +
        price * (width + gap) * indexHoleCount w (gap + size)) / (4 * width) :=
      (div_le_div_iff_of_pos_right hden).mpr hq
    _ = _ := by
      unfold longRate longRemainder longCharge
      field_simp
      ring

end Erdos197Density.Rows

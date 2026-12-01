import Erdos197Density.Counting

namespace Erdos197Density

private theorem floor_count_scale {X : ℝ} (hX : 2 ≤ X) :
    2 ≤ ⌊X⌋₊ ∧ (⌊X⌋₊ : ℝ) ≤ X ∧ X < (⌊X⌋₊ : ℝ) + 1 ∧
      (⌊X⌋₊ : ℝ) / Real.log ⌊X⌋₊ ≤ 2 * (X / Real.log X) := by
  have hN : 2 ≤ ⌊X⌋₊ := Nat.le_floor hX
  have hNtwo : (2 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < ⌊X⌋₊ := by linarith
  have hXpos : 0 < X := by linarith
  have hlo := Nat.floor_le (by linarith : 0 ≤ X)
  have hhi := Nat.lt_floor_add_one X
  have hlogN : 0 < Real.log (⌊X⌋₊ : ℝ) := Real.log_pos (by linarith)
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hl2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hNtwo
  have hlog := Real.log_le_log hXpos (show X ≤ 2 * (⌊X⌋₊ : ℝ) by linarith)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hNpos.ne'] at hlog
  refine ⟨hN, hlo, hhi, ?_⟩
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hlogN hlogX).mpr
  nlinarith

private theorem real_one_le_div_log {X : ℝ} (hX : 2 ≤ X) : 1 ≤ X / Real.log X := by
  have hXpos : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  exact (le_div_iff₀ hlog).mpr (by linarith [Real.log_le_sub_one_of_pos hXpos])

/-- A natural-endpoint half-count estimate gives the same bound at every real endpoint. -/
theorem HalfCountEstimate.real_floor {S : Set ℕ} (h : HalfCountEstimate S) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      |(count S ⌊X⌋₊ : ℝ) - X / 2| ≤ C * (X / Real.log X) := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨2 * C + 1, by positivity, ?_⟩
  intro X hX
  obtain ⟨hN, hlo, hhi, hratio⟩ := floor_count_scale hX
  have hmain := hbound ⌊X⌋₊ hN
  have hround : |(⌊X⌋₊ : ℝ) / 2 - X / 2| ≤ 1 := by
    rw [abs_of_nonpos (by linarith : (⌊X⌋₊ : ℝ) / 2 - X / 2 ≤ 0)]
    linarith
  have herror : |(count S ⌊X⌋₊ : ℝ) - X / 2| ≤
      |(count S ⌊X⌋₊ : ℝ) - (⌊X⌋₊ : ℝ) / 2| + 1 := by
    have htri := abs_add_le ((count S ⌊X⌋₊ : ℝ) - (⌊X⌋₊ : ℝ) / 2)
      ((⌊X⌋₊ : ℝ) / 2 - X / 2)
    have hid : (count S ⌊X⌋₊ : ℝ) - (⌊X⌋₊ : ℝ) / 2 +
        ((⌊X⌋₊ : ℝ) / 2 - X / 2) = (count S ⌊X⌋₊ : ℝ) - X / 2 := by ring
    rw [hid] at htri
    linarith
  have hbudget := real_one_le_div_log hX
  have hscaled := mul_le_mul_of_nonneg_left hratio hC.le
  nlinarith

/-- Sparse natural counts have the corresponding bound at real endpoints. -/
theorem SparseCountEstimate.real_floor {S : Set ℕ} (h : SparseCountEstimate S) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      (count S ⌊X⌋₊ : ℝ) ≤ C * (X / Real.log X) := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨2 * C, by positivity, ?_⟩
  intro X hX
  obtain ⟨hN, _, _, hratio⟩ := floor_count_scale hX
  exact (hbound ⌊X⌋₊ hN).trans (by nlinarith [mul_le_mul_of_nonneg_left hratio hC.le])

/-- The odd-modulus constant remains uniform when endpoints are real. -/
theorem OddResidueEstimate.real_floor {S : Set ℕ} (h : OddResidueEstimate S) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, ∀ d a : ℕ, 2 ≤ X → Odd d →
      |(residueCount S ⌊X⌋₊ d a : ℝ) - X / (2 * d)| ≤
        C * (X / ((d : ℝ) * Real.log X) + (Real.log X) ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := h
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D := 2 * C + 1 / (Real.log 2) ^ 2
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro X d a hX hd
  obtain ⟨hN, hlo, hhi, hratio⟩ := floor_count_scale hX
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd.pos
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd.pos
  have hlogN : 0 < Real.log (⌊X⌋₊ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊X⌋₊))
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogle := Real.log_le_log (show (0 : ℝ) < ⌊X⌋₊ by exact_mod_cast (by omega : 0 < ⌊X⌋₊)) hlo
  have hsq := pow_le_pow_left₀ hlogN.le hlogle 2
  have hfirst : (⌊X⌋₊ : ℝ) / ((d : ℝ) * Real.log ⌊X⌋₊) ≤
      2 * (X / ((d : ℝ) * Real.log X)) := by
    have h := div_le_div_of_nonneg_right hratio hdpos.le
    convert h using 1 <;> ring
  have hround : |(⌊X⌋₊ : ℝ) / (2 * d) - X / (2 * d)| ≤ 1 := by
    rw [abs_of_nonpos (div_le_div_of_nonneg_right hlo (by positivity) |> sub_nonpos.mpr)]
    have hgap : (X - (⌊X⌋₊ : ℝ)) / (2 * d) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    convert hgap using 1
    ring
  have herror : |(residueCount S ⌊X⌋₊ d a : ℝ) - X / (2 * d)| ≤
      |(residueCount S ⌊X⌋₊ d a : ℝ) - (⌊X⌋₊ : ℝ) / (2 * d)| + 1 := by
    have htri := abs_add_le ((residueCount S ⌊X⌋₊ d a : ℝ) - (⌊X⌋₊ : ℝ) / (2 * d))
      ((⌊X⌋₊ : ℝ) / (2 * d) - X / (2 * d))
    have hid : (residueCount S ⌊X⌋₊ d a : ℝ) - (⌊X⌋₊ : ℝ) / (2 * d) +
        ((⌊X⌋₊ : ℝ) / (2 * d) - X / (2 * d)) =
          (residueCount S ⌊X⌋₊ d a : ℝ) - X / (2 * d) := by ring
    rw [hid] at htri
    linarith
  have hmain := hbound ⌊X⌋₊ d a hN hd
  have hl2le := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX
  have hsq2 := pow_le_pow_left₀ hl2.le hl2le 2
  have hbudget : (1 : ℝ) ≤ 1 / (Real.log 2) ^ 2 * (Real.log X) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hsq2 (show (0 : ℝ) ≤ 1 / (Real.log 2) ^ 2 by positivity)
    have heq : 1 / (Real.log 2) ^ 2 * (Real.log 2) ^ 2 = 1 := by field_simp
    rwa [heq] at hm
  have hfirstpos : 0 ≤ X / ((d : ℝ) * Real.log X) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left (add_le_add hfirst hsq) hC.le
  dsimp [D]
  nlinarith [sq_nonneg (Real.log X), mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Real.log 2) ^ 2) hfirstpos]

end Erdos197Density

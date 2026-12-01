import Erdos197Density.DifferenceProfiles

namespace Erdos197Density.Rows

open MeasureTheory

/-- The sampled difference profile is integrable on every bounded interval. -/
theorem sampledProfile_intervalIntegrable {n : ℕ} (w : Row n) (q : ℕ) (a b : ℝ) :
    IntervalIntegrable (sampledProfile w q) volume a b := by
  let : IsFiniteMeasure (volume.restrict (Set.uIcc a b)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (isCompact_uIcc : IsCompact (Set.uIcc a b)).measure_lt_top⟩
  apply IntegrableOn.intervalIntegrable
  apply Integrable.of_bound (sampledProfile_measurable w q).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun t => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sampledProfile_unit w q t).1] using
      (sampledProfile_unit w q t).2

/-- Each complete sampling cell has the expected constant integral. -/
theorem sampledProfile_integral_cell {n : ℕ} (w : Row n) (hn : 0 < n)
    (q : ℕ) (hq : 0 < q) (k : ℕ) :
    (∫ t in (q : ℝ) * k / n..(q : ℝ) * (k + 1 : ℕ) / n, sampledProfile w q t) =
      (q : ℝ) / (n : ℝ) ^ 2 * (expectedDiscordance w (q * k) : ℝ) := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hqp : (0 : ℝ) < q := by exact_mod_cast hq
  have horder : (q : ℝ) * k / n ≤ (q : ℝ) * (k + 1 : ℕ) / n := by
    gcongr
    exact_mod_cast Nat.le_succ k
  have hcell : Set.EqOn (sampledProfile w q)
      (fun _ => (expectedDiscordance w (q * k) : ℝ) / n)
      (Set.Ioo ((q : ℝ) * k / n) ((q : ℝ) * (k + 1 : ℕ) / n)) := by
    intro t ht
    have hlo := (div_lt_iff₀ hnp).mp ht.1
    have hhi := (lt_div_iff₀ hnp).mp ht.2
    have hfloor : ⌊(n : ℝ) * t / q⌋₊ = k := by
      apply Nat.floor_eq_on_Ico
      constructor
      · apply (le_div_iff₀ hqp).mpr
        nlinarith only [hlo]
      · apply (div_lt_iff₀ hqp).mpr
        push_cast at hhi
        nlinarith only [hhi]
    simp only [sampledProfile, hfloor]
  rw [intervalIntegral.integral_congr_Ioo_of_le horder hcell, intervalIntegral.integral_const]
  push_cast
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem sum_expected_range {n : ℕ} (w : Row n) (q : ℕ) (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, (expectedDiscordance w (q * d) : ℝ)) =
      ∑ d ∈ Finset.range (N + 1), (expectedDiscordance w (q * d) : ℝ) := by
  apply Finset.sum_subset
  · intro d hd
    simp only [Finset.mem_Icc, Finset.mem_range] at *
    omega
  · intro d hd hnot
    have hzero : d = 0 := by
      simp only [Finset.mem_Icc, Finset.mem_range] at *
      omega
    simp only [hzero, Nat.mul_zero, expectedDiscordance_zero, Rat.cast_zero]

/-- The union of all full cells has integral exactly half the normalized pair count. -/
theorem sampledProfile_integral_full_cells {n : ℕ} (w : Row n) (hn : 0 < n)
    (q : ℕ) (hq : 0 < q) :
    (∫ t in (0 : ℝ)..(q : ℝ) * (n / q + 1 : ℕ) / n, sampledProfile w q t) =
      normalizedPairCount w q / 2 := by
  let a : ℕ → ℝ := fun k => (q : ℝ) * k / n
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := a) (n := n / q + 1)
    (fun k _ => sampledProfile_intervalIntegrable w q (a k) (a (k + 1)))
  simp only [a, Nat.cast_zero, mul_zero, zero_div] at hsum
  rw [← hsum]
  simp_rw [sampledProfile_integral_cell w hn q hq]
  rw [← Finset.mul_sum, ← sum_expected_range]
  unfold normalizedPairCount
  ring

/-- The final, possibly incomplete cell costs at most `q/n` in the profile integral. -/
theorem sampledProfile_integral_error {n : ℕ} (w : Row n) (hn : 0 < n)
    (q : ℕ) (hq : 0 < q) :
    |(∫ t in Set.Icc (0 : ℝ) 1, sampledProfile w q t) - normalizedPairCount w q / 2| ≤
      (q : ℝ) / n := by
  let A : ℝ := (q : ℝ) * (n / q + 1 : ℕ) / n
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hlowerNat : n ≤ q * (n / q + 1) := by
    have := Nat.div_add_mod n q
    have := Nat.mod_lt n hq
    nlinarith
  have hupperNat : q * (n / q + 1) ≤ n + q := by
    have := Nat.div_add_mod n q
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hA : 1 ≤ A := by
    apply (le_div_iff₀ hnp).mpr
    simpa only [one_mul] using (show (n : ℝ) ≤ (q : ℝ) * (n / q + 1 : ℕ) by exact_mod_cast hlowerNat)
  have hsize : A - 1 ≤ (q : ℝ) / n := by
    have hh : (q : ℝ) * (n / q + 1 : ℕ) ≤ n + q := by exact_mod_cast hupperNat
    apply (le_div_iff₀ hnp).mpr
    dsimp [A]
    field_simp
    nlinarith only [hh]
  have htail : |∫ t in (1 : ℝ)..A, sampledProfile w q t| ≤ (q : ℝ) / n := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := sampledProfile w q) (a := (1 : ℝ)) (b := A)
      (C := 1) (fun t _ => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sampledProfile_unit w q t).1] using
          (sampledProfile_unit w q t).2)
    simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hA)] at hnorm
    exact hnorm.trans hsize
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (sampledProfile_intervalIntegrable w q 0 1) (sampledProfile_intervalIntegrable w q 1 A)
  rw [show A = (q : ℝ) * (n / q + 1 : ℕ) / n from rfl,
    sampledProfile_integral_full_cells w hn q hq] at hsplit
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have he : (∫ t in (0 : ℝ)..1, sampledProfile w q t) - normalizedPairCount w q / 2 =
      -(∫ t in (1 : ℝ)..A, sampledProfile w q t) := by
    change (∫ t in (0 : ℝ)..1, sampledProfile w q t) +
      (∫ t in (1 : ℝ)..A, sampledProfile w q t) = normalizedPairCount w q / 2 at hsplit
    linarith
  rw [he, abs_neg]
  exact htail

end Erdos197Density.Rows

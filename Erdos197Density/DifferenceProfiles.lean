import Erdos197Density.DifferenceCounts
import Erdos197Density.Rows.Recurrence

namespace Erdos197Density.Rows

open MeasureTheory

private theorem pairScore_le_two (a b : Option Bool) : pairScore a b ≤ 2 := by
  cases a <;> cases b <;> simp [pairScore]
  split_ifs <;> decide

theorem score_le_twice_length {n : ℕ} (w : Row n) (gap : ℕ) :
    score w gap ≤ 2 * (n - gap) := by
  rw [score_eq_indexScore, indexScore]
  calc
    _ ≤ ∑ _i ∈ Finset.range (n - gap), 2 :=
      Finset.sum_le_sum fun _ _ => pairScore_le_two _ _
    _ = 2 * (n - gap) := by simp [Nat.mul_comm]

theorem expectedDiscordance_nonneg {n : ℕ} (w : Row n) (gap : ℕ) :
    0 ≤ expectedDiscordance w gap := by
  unfold expectedDiscordance
  split_ifs <;> positivity

theorem expectedDiscordance_le_length {n : ℕ} (w : Row n) (gap : ℕ) :
    expectedDiscordance w gap ≤ (n - gap : ℕ) := by
  unfold expectedDiscordance
  split_ifs
  · apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 2)).mpr
    have h := score_le_twice_length w gap
    exact_mod_cast (by simpa only [Nat.mul_comm] using h)
  · positivity

@[simp] theorem expectedDiscordance_zero {n : ℕ} (w : Row n) : expectedDiscordance w 0 = 0 := by
  simp [expectedDiscordance]

theorem sampledProfile_unit {n : ℕ} (w : Row n) (q : ℕ) (t : ℝ) :
    0 ≤ sampledProfile w q t ∧ sampledProfile w q t ≤ 1 := by
  have hnonneg : ∀ gap, (0 : ℝ) ≤ (expectedDiscordance w gap : ℝ) := by
    intro gap
    exact_mod_cast expectedDiscordance_nonneg w gap
  have hle : ∀ gap, (expectedDiscordance w gap : ℝ) ≤ n := by
    intro gap
    have hq := expectedDiscordance_le_length w gap
    have hnat : n - gap ≤ n := Nat.sub_le _ _
    exact_mod_cast hq.trans (by exact_mod_cast hnat)
  constructor
  · exact div_nonneg (hnonneg _) (Nat.cast_nonneg _)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [sampledProfile]
    · exact (div_le_one (by exact_mod_cast hn : (0 : ℝ) < n)).mpr (hle _)

theorem sampledProfile_doubled {n : ℕ} (w : Row n) (q : ℕ) (hq : 0 < q) (t : ℝ) :
    sampledProfile w (2 * q) (2 * t) =
      (expectedDiscordance w (2 * (q * ⌊(n : ℝ) * t / q⌋₊)) : ℝ) / n := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have he : (n : ℝ) * (2 * t) / (2 * q : ℕ) = (n : ℝ) * t / q := by
    push_cast
    field_simp
  simp only [sampledProfile, he, Nat.mul_assoc]


theorem sampledProfile_measurable {n : ℕ} (w : Row n) (q : ℕ) :
    Measurable (sampledProfile w q) := by
  have hcount : Measurable (fun gap : ℕ => (expectedDiscordance w (q * gap) : ℝ)) :=
    measurable_of_countable _
  exact (hcount.comp ((measurable_const.mul measurable_id).div_const (q : ℝ)).nat_floor).div_const _


@[simp] theorem expectedDiscordance_eq_zero_of_le {n : ℕ} (w : Row n) {gap : ℕ}
    (hgap : n ≤ gap) : expectedDiscordance w gap = 0 := by
  simp [expectedDiscordance, not_lt.mpr hgap]

theorem sampledProfile_eq_zero_of_nonpos {n : ℕ} (w : Row n) (q : ℕ) {t : ℝ}
    (ht : t ≤ 0) : sampledProfile w q t = 0 := by
  have harg : (n : ℝ) * t / q ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ht) (Nat.cast_nonneg _)
  have hfloor : ⌊(n : ℝ) * t / q⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  simp only [sampledProfile, hfloor, Nat.mul_zero, expectedDiscordance_zero, Rat.cast_zero, zero_div]

theorem sampledProfile_eq_zero_above_support {n : ℕ} (w : Row n) (hn : 0 < n)
    (q : ℕ) (hq : 0 < q) {t : ℝ} (ht : 1 + (q : ℝ) / n ≤ t) :
    sampledProfile w q t = 0 := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hqp : (0 : ℝ) < q := by exact_mod_cast hq
  have hleft : (n : ℝ) + q ≤ n * t := by
    have hratio : (q : ℝ) / n ≤ t - 1 := by linarith
    have hmul := (div_le_iff₀ hnp).mp hratio
    nlinarith
  have hfloor := Nat.lt_floor_add_one ((n : ℝ) * t / q)
  have hright := (div_lt_iff₀ hqp).mp hfloor
  have hgap : n ≤ q * ⌊(n : ℝ) * t / q⌋₊ := by
    have hreal : (n : ℝ) ≤ q * (⌊(n : ℝ) * t / q⌋₊ : ℝ) := by nlinarith
    exact_mod_cast hreal
  simp only [sampledProfile, expectedDiscordance_eq_zero_of_le w hgap, Rat.cast_zero, zero_div]

end Erdos197Density.Rows

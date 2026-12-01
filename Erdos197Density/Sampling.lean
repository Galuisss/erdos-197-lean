import Erdos197Density.DifferenceIntegrals
import Erdos197Density.PairCounts
import Erdos197Density.Profile

namespace Erdos197Density.Rows

open Filter MeasureTheory
open scoped Topology

/-- The sampled lattice point lies at most one mesh width below its argument. -/
theorem samplePoint_bounds (n q : ℕ) (hn : 0 < n) (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ samplePoint n q t ∧ samplePoint n q t ≤ t ∧ t - samplePoint n q t ≤ (q : ℝ) / n := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hqp : (0 : ℝ) < q := by exact_mod_cast hq
  have hf₁ := Nat.floor_le (show 0 ≤ (n : ℝ) * t / q by positivity)
  have hf₂ := Nat.lt_floor_add_one ((n : ℝ) * t / q)
  have hm₁ := (le_div_iff₀ hqp).mp hf₁
  have hm₂ := (div_lt_iff₀ hqp).mp hf₂
  simp only [samplePoint, Nat.cast_mul]
  refine ⟨by positivity, ?_, ?_⟩
  · apply (div_le_iff₀ hnp).mpr
    nlinarith only [hm₁]
  · have hnum : (n : ℝ) * t - q * (⌊(n : ℝ) * t / q⌋₊ : ℝ) ≤ q := by
      nlinarith only [hm₂]
    calc
      t - (q : ℝ) * (⌊(n : ℝ) * t / q⌋₊ : ℝ) / n =
          ((n : ℝ) * t - q * (⌊(n : ℝ) * t / q⌋₊ : ℝ)) / n := by field_simp
      _ ≤ (q : ℝ) / n := div_le_div_of_nonneg_right hnum hnp.le

theorem tendsto_samplePoint {length : ℕ → ℕ} (hlength : Tendsto length atTop atTop)
    (hpos : ∀ i, 0 < length i) (q : ℕ) (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun i => samplePoint (length i) q t) atTop (nhds t) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun i => ?_)
    (((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp hlength).const_div_atTop (q : ℝ))
  have hs := samplePoint_bounds (length i) q (hpos i) hq ht
  rw [abs_of_nonpos (sub_nonpos.mpr hs.2.1)]
  change -(samplePoint (length i) q t - t) ≤ (q : ℝ) / (length i : ℝ)
  linarith only [hs.2.2]

theorem truncatedProfile_measurable {n : ℕ} (w : Row n) (q : ℕ) :
    Measurable (truncatedProfile w q) :=
  (sampledProfile_measurable w q).indicator measurableSet_Icc

theorem truncatedProfile_unit {n : ℕ} (w : Row n) (q : ℕ) (t : ℝ) :
    0 ≤ truncatedProfile w q t ∧ truncatedProfile w q t ≤ 1 := by
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · simpa only [truncatedProfile, Set.indicator_of_mem ht] using sampledProfile_unit w q t
  · simp only [truncatedProfile, Set.indicator_of_notMem ht]
    norm_num

theorem truncatedProfile_support {n : ℕ} (w : Row n) (q : ℕ) (t : ℝ)
    (ht : t ∉ Set.Icc (0 : ℝ) 1) : truncatedProfile w q t = 0 :=
  Set.indicator_of_notMem ht _

theorem truncatedProfile_le_sampledProfile {n : ℕ} (w : Row n) (q : ℕ) (t : ℝ) :
    truncatedProfile w q t ≤ sampledProfile w q t := by
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · simp only [truncatedProfile, Set.indicator_of_mem ht, le_refl]
  · simpa only [truncatedProfile, Set.indicator_of_notMem ht] using (sampledProfile_unit w q t).1

theorem integral_truncatedProfile {n : ℕ} (w : Row n) (q : ℕ) :
    (∫ t in Set.Icc (0 : ℝ) 1, truncatedProfile w q t) =
      ∫ t in Set.Icc (0 : ℝ) 1, sampledProfile w q t := by
  simp only [truncatedProfile, setIntegral_indicator measurableSet_Icc, Set.inter_self]

theorem truncatedProfile_mass_error {n : ℕ} (w : Row n) (hn : 0 < n) (q : ℕ) (hq : 0 < q) :
    |profileMass (truncatedProfile w q) - normalizedPairCount w q| ≤ 2 * ((q : ℝ) / n) := by
  have h := mul_le_mul_of_nonneg_left (sampledProfile_integral_error w hn q hq) (by norm_num : (0 : ℝ) ≤ 2)
  have he : profileMass (truncatedProfile w q) - normalizedPairCount w q =
      2 * ((∫ t in Set.Icc (0 : ℝ) 1, sampledProfile w q t) - normalizedPairCount w q / 2) := by
    rw [profileMass, integral_truncatedProfile]
    ring
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact h

/-- Truncating the second profile preserves the upper bound of the exact coupled lattice count. -/
theorem truncatedProfile_coupled_le {n : ℕ} (w : Row n) (q : ℕ) (hq : 0 < q)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    truncatedProfile w q t + 2 * truncatedProfile w (2 * q) (2 * t) ≤
      ((expectedDiscordance w (q * ⌊(n : ℝ) * t / q⌋₊) : ℝ) +
        2 * (expectedDiscordance w (2 * (q * ⌊(n : ℝ) * t / q⌋₊)) : ℝ)) / n := by
  have hle := truncatedProfile_le_sampledProfile w (2 * q) (2 * t)
  rw [truncatedProfile, Set.indicator_of_mem ht]
  rw [sampledProfile_doubled w q hq] at hle
  let a : ℝ := expectedDiscordance w (q * ⌊(n : ℝ) * t / q⌋₊)
  let b : ℝ := expectedDiscordance w (2 * (q * ⌊(n : ℝ) * t / q⌋₊))
  change a / n + 2 * truncatedProfile w (2 * q) (2 * t) ≤ (a + 2 * b) / n
  change truncatedProfile w (2 * q) (2 * t) ≤ b / n at hle
  calc
    _ ≤ a / n + 2 * (b / n) := by linarith only [hle]
    _ = (a + 2 * b) / n := by ring

/-- Normalized expected counts decrease along successive refinements of a dyadic modulus. -/
theorem normalizedPairCount_dyadic_antitone {n : ℕ} (w : Row n) (q : ℕ) (hq : 0 < q) :
    Antitone (fun m : ℕ => normalizedPairCount w (2 ^ m * q)) := by
  apply antitone_nat_of_succ_le
  intro m
  have h := normalizedPairCount_dyadic_mono w (2 ^ m * q) (by positivity)
  convert h using 1
  congr 1
  ring

end Erdos197Density.Rows

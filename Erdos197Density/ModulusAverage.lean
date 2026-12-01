import Erdos197Density.ProfileCompactness

namespace Erdos197Density

/-- Averaging adjacent coupled inequalities leaves only the first and last boundary terms. -/
theorem cesaro_coupled_bound (a b : ℕ → ℝ) (K : ℕ) (c : ℝ)
    (hbound : ∀ m, m ≤ K → a m + 2 * b (m + 1) ≤ c)
    (hfirst : b 0 ≤ 1) (hlast : 0 ≤ b (K + 1)) :
    (∑ m ∈ Finset.range (K + 1), a m) / (K + 1 : ℝ) +
      2 * ((∑ m ∈ Finset.range (K + 1), b m) / (K + 1 : ℝ)) ≤
        c + 2 / (K + 1 : ℝ) := by
  have hsum : (∑ m ∈ Finset.range (K + 1), (a m + 2 * b (m + 1))) ≤ (K + 1 : ℝ) * c := by
    calc
      _ ≤ ∑ _m ∈ Finset.range (K + 1), c :=
        Finset.sum_le_sum fun m hm => hbound m (by have := Finset.mem_range.mp hm; omega)
      _ = (K + 1 : ℝ) * c := by simp
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hshift : (∑ m ∈ Finset.range (K + 1), b (m + 1)) =
      (∑ m ∈ Finset.range (K + 1), b m) + b (K + 1) - b 0 := by
    have h₁ := Finset.sum_range_succ' b (K + 1)
    have h₂ := Finset.sum_range_succ b (K + 1)
    linarith
  have htotal : (∑ m ∈ Finset.range (K + 1), a m) +
      2 * (∑ m ∈ Finset.range (K + 1), b m) ≤ (K + 1 : ℝ) * c + 2 := by
    rw [hshift] at hsum
    linarith
  have hden : (0 : ℝ) < K + 1 := by positivity
  calc
    _ = ((∑ m ∈ Finset.range (K + 1), a m) +
        2 * (∑ m ∈ Finset.range (K + 1), b m)) / (K + 1 : ℝ) := by ring
    _ ≤ ((K + 1 : ℝ) * c + 2) / (K + 1 : ℝ) :=
      div_le_div_of_nonneg_right htotal hden.le
    _ = c + 2 / (K + 1 : ℝ) := by field_simp

end Erdos197Density

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

/-- Finite coupled chains at every dyadic depth yield the averaged profile in the paper. -/
theorem hasAveragedProfile_of_finite_chains
    (single joint : ℝ → ℝ) (lowerBound : ℝ)
    (hsingleInt : IntegrableOn single (Set.Icc (0 : ℝ) 1))
    (hjointInt : IntegrableOn joint (Set.Icc (0 : ℝ) 1))
    (hchains : ∀ K : ℕ, ∃ z : ℕ → ℝ → ℝ, FiniteProfileChain single joint lowerBound K z) :
    HasAveragedProfile single joint lowerBound := by
  classical
  choose z hz using hchains
  let f : ℕ → ℝ → ℝ := fun K t => (∑ m ∈ Finset.range (K + 1), z K m t) / (K + 1 : ℝ)
  have hden : ∀ K : ℕ, (0 : ℝ) < K + 1 := fun K => by positivity
  have hindex : ∀ K m : ℕ, m ∈ Finset.range (K + 1) → m ≤ K := by
    intro K m hm
    have := Finset.mem_range.mp hm
    omega
  have hmeas : ∀ K, Measurable (f K) := by
    intro K
    exact (Finset.measurable_sum _ fun m hm => (hz K).measurable m (by have := hindex K m hm; omega)).div_const _
  have hunit : ∀ K t, 0 ≤ f K t ∧ f K t ≤ 1 := by
    intro K t
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun m hm => ((hz K).unit m (by have := hindex K m hm; omega) t).1) (hden K).le
    · apply (div_le_one (hden K)).mpr
      calc
        (∑ m ∈ Finset.range (K + 1), z K m t) ≤ ∑ _m ∈ Finset.range (K + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun m hm => ((hz K).unit m (by have := hindex K m hm; omega) t).2
        _ = (K + 1 : ℝ) := by simp
  have hsupport : ∀ K t, t ∉ Set.Icc (0 : ℝ) 1 → f K t = 0 := by
    intro K t ht
    change (∑ m ∈ Finset.range (K + 1), z K m t) / (K + 1 : ℝ) = 0
    rw [Finset.sum_eq_zero (fun m hm => (hz K).support m (by have := hindex K m hm; omega) t ht), zero_div]
  have hsingle : ∀ K, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), f K t ≤ single t := by
    intro K
    have hall : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
        ∀ m ∈ Finset.range (K + 1), z K m t ≤ single t :=
      (Finset.eventually_all _).mpr fun m hm => (hz K).single_bound m (hindex K m hm)
    filter_upwards [hall] with t ht
    apply (div_le_iff₀ (hden K)).mpr
    have hsum := Finset.sum_le_sum ht
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm] using hsum
  have hjoint : ∀ K, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      f K t + 2 * f K (2 * t) ≤ joint t / 2 + 2 / (K + 1 : ℝ) := by
    intro K
    have hall : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
        ∀ m ∈ Finset.range (K + 1), z K m t + 2 * z K (m + 1) (2 * t) ≤ joint t / 2 :=
      (Finset.eventually_all _).mpr fun m hm => (hz K).joint_bound m (hindex K m hm)
    filter_upwards [hall] with t ht
    apply cesaro_coupled_bound (fun m => z K m t) (fun m => z K m (2 * t)) K (joint t / 2)
    · intro m hm
      exact ht m (Finset.mem_range.mpr (by omega))
    · exact ((hz K).unit 0 (by omega) (2 * t)).2
    · exact ((hz K).unit (K + 1) le_rfl (2 * t)).1
  have hmass : ∀ K, lowerBound ≤ profileMass (f K) := by
    intro K
    have hint : ∀ m ∈ Finset.range (K + 1), IntegrableOn (z K m) (Set.Icc (0 : ℝ) 1) := by
      intro m hm
      apply Integrable.of_bound ((hz K).measurable m (by have := hindex K m hm; omega)).aestronglyMeasurable 1
      exact Eventually.of_forall fun t => by
        have hu := (hz K).unit m (by have := hindex K m hm; omega) t
        simpa only [Real.norm_eq_abs, abs_of_nonneg hu.1] using hu.2
    have he : profileMass (f K) =
        (∑ m ∈ Finset.range (K + 1), profileMass (z K m)) / (K + 1 : ℝ) := by
      simp only [f, profileMass, integral_div, integral_finsetSum _ hint, ← Finset.mul_sum]
      ring
    rw [he]
    apply (le_div_iff₀ (hden K)).mpr
    calc
      lowerBound * (K + 1 : ℝ) = ∑ _m ∈ Finset.range (K + 1), lowerBound := by simp [mul_comm]
      _ ≤ ∑ m ∈ Finset.range (K + 1), profileMass (z K m) :=
        Finset.sum_le_sum fun m hm => (hz K).mass m (hindex K m hm)
  have herror : Tendsto (fun K : ℕ => 2 / (K + 1 : ℝ)) atTop (nhds 0) := by
    have ht : Tendsto (fun K : ℕ => (K + 1 : ℝ)) atTop atTop := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop : Tendsto (fun K : ℕ => (K : ℝ)) atTop atTop).comp (tendsto_add_atTop_nat 1)
    exact ht.const_div_atTop 2
  exact hasAveragedProfile_of_approximate_profiles single joint lowerBound
    hsingleInt hjointInt f hmeas hunit hsupport _ herror hsingle hjoint hmass

end Erdos197Density

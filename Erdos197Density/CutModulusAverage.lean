import Erdos197Density.Sampling
import Erdos197Density.ProfileFiniteLimits
import Erdos197Density.ModulusAverage

namespace Erdos197Density

open Filter MeasureTheory Rows
open scoped Topology

/-- Actual cut rows and valid sampled row envelopes yield the finite dyadic profile chain. -/
theorem exists_finiteProfileChain_of_cut_sequence
    (single joint : ℝ → ℝ) (lowerBound : ℝ) (K : ℕ)
    (hsingleInt : IntegrableOn single (Set.Icc (0 : ℝ) 1))
    (hjointInt : IntegrableOn joint (Set.Icc (0 : ℝ) 1))
    (length : ℕ → ℕ) (hlength : Tendsto length atTop atTop) (hlengthPos : ∀ i, 0 < length i)
    (row : ∀ i, Row (length i)) (q : ℕ) (hq : 0 < q)
    (singleUpper jointUpper : ℕ → ℕ → ℝ → ℝ)
    (hsingleLim : ∀ m, m ≤ K → ProfileEnvelopeLimit single (singleUpper m))
    (hjointLim : ∀ m, m ≤ K → ProfileEnvelopeLimit (fun t => joint t / 2) (jointUpper m))
    (hsingle : ∀ m, m ≤ K → ∀ i,
      ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
        sampledProfile (row i) (2 ^ m * q) t ≤ singleUpper m i t)
    (hjoint : ∀ m, m ≤ K → ∀ i,
      ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
        ((expectedDiscordance (row i) ((2 ^ m * q) * ⌊(length i : ℝ) * t / (2 ^ m * q)⌋₊) : ℝ) +
          2 * (expectedDiscordance (row i) (2 * ((2 ^ m * q) * ⌊(length i : ℝ) * t / (2 ^ m * q)⌋₊)) : ℝ)) /
            length i ≤ jointUpper m i t)
    (error : ℕ → ℝ) (herror : Tendsto error atTop (nhds 0))
    (hcount : ∀ i, lowerBound - error i ≤ normalizedPairCount (row i) (2 ^ (K + 1) * q)) :
    ∃ z : ℕ → ℝ → ℝ, FiniteProfileChain single joint lowerBound K z := by
  let f : ℕ → ℕ → ℝ → ℝ := fun m i => truncatedProfile (row i) (2 ^ m * q)
  have hmodulus : ∀ m : ℕ, 0 < 2 ^ m * q := fun m => by positivity
  let totalError : ℕ → ℝ := fun i => error i + 2 * ((2 ^ (K + 1) * q : ℕ) : ℝ) / length i
  have htotalError : Tendsto totalError atTop (nhds 0) := by
    have hmesh := ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp hlength).const_div_atTop
      (2 * ((2 ^ (K + 1) * q : ℕ) : ℝ))
    simpa only [totalError, Function.comp_def, add_zero] using herror.add hmesh
  apply exists_finiteProfileChain_of_profile_sequences single joint lowerBound K hsingleInt hjointInt
    f (fun m i => truncatedProfile_measurable _ _)
    (fun m i t => truncatedProfile_unit _ _ _)
    (fun m i t => truncatedProfile_support _ _ _) singleUpper jointUpper hsingleLim hjointLim
    ?_ ?_ totalError htotalError ?_
  · intro m hm i
    filter_upwards [hsingle m hm i] with t ht
    exact (truncatedProfile_le_sampledProfile _ _ _).trans ht
  · intro m hm i
    filter_upwards [hjoint m hm i, ae_restrict_mem measurableSet_Icc] with t ht htin
    have hstep : 2 ^ (m + 1) * q = 2 * (2 ^ m * q) := by ring
    dsimp [f]
    rw [hstep]
    apply (truncatedProfile_coupled_le (row i) (2 ^ m * q) (hmodulus m) htin).trans
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using ht
  · intro m hm i
    have hmass := truncatedProfile_mass_error (row i) (hlengthPos i) (2 ^ m * q) (hmodulus m)
    have hcoarse := normalizedPairCount_dyadic_antitone (row i) q hq (show m ≤ K + 1 by omega)
    have hmodle : 2 ^ m * q ≤ 2 ^ (K + 1) * q := by
      gcongr
      omega
    have hmesh : 2 * ((2 ^ m * q : ℕ) : ℝ) / length i ≤
        2 * ((2 ^ (K + 1) * q : ℕ) : ℝ) / length i := by
      gcongr
    have hmasslo := (abs_le.mp hmass).1
    dsimp at hcoarse
    dsimp [totalError, f]
    simp only [mul_div_assoc] at hmesh ⊢
    nlinarith only [hcount i, hcoarse, hmasslo, hmesh]

end Erdos197Density

import Erdos197Density.DifferenceCounts

/-! Sequences of actual cut rows at a fixed finite family of dyadic moduli. -/

namespace Erdos197Density

open Filter MeasureTheory Rows
open scoped Topology

structure DyadicCutSequence (single joint : ℝ → ℝ) (lowerBound : ℝ) (K q : ℕ) where
  length : ℕ → ℕ
  row : ∀ i, Row (length i)
  error : ℕ → ℝ
  modulus_pos : 0 < q
  length_tendsto : Tendsto length atTop atTop
  length_pos : ∀ i, 0 < length i
  error_tendsto : Tendsto error atTop (nhds 0)
  error_bounded : ∃ C : ℝ, ∀ i, |error i| ≤ C
  single_bound : ∀ m, m ≤ K → ∀ i,
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      sampledProfile (row i) (2 ^ m * q) t ≤
        single (samplePoint (length i) (2 ^ m * q) t) + error i
  joint_bound : ∀ m, m ≤ K → ∀ i,
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      ((expectedDiscordance (row i) ((2 ^ m * q) * ⌊(length i : ℝ) * t / (2 ^ m * q)⌋₊) : ℝ) +
        2 * (expectedDiscordance (row i)
          (2 * ((2 ^ m * q) * ⌊(length i : ℝ) * t / (2 ^ m * q)⌋₊)) : ℝ)) / length i ≤
            joint (samplePoint (length i) (2 ^ m * q) t) / 2 + error i
  fine_count : ∀ i,
    lowerBound - error i ≤ normalizedPairCount (row i) (2 ^ (K + 1) * q)

end Erdos197Density

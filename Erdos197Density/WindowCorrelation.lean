import Erdos197Density.WindowSampleProfiles
import Erdos197Density.WindowSampleGrid

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology
open WindowAffineGeometry

noncomputable section

/-- Residue independence transfers to progression parameters by the two-coordinate map. -/
theorem HalfResidueProfileLimits.sample_pair_limit {ratio : ℝ} {w : NearFullWindows ratio}
    {φ : ℕ → ℕ} (h : HalfResidueProfileLimits w φ) (hφ : StrictMono φ)
    {j k : ℕ} (hjk : j < k) (marked₁ marked₂ : Bool)
    {A B C D ε : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hC : 0 < C)
    (hCD : C ≤ D) (hB : B ≤ ratio) (hD : D ≤ ratio) (hε : 0 < ε)
    (hsafe : region j k hjk A B C D ⊆
      Set.Icc (1 + ε) (ratio - ε) ×ˢ Set.Icc (1 + ε) (ratio - ε)) :
    Tendsto (fun n =>
      (∑ p ∈ samplePairs (w (φ n)).scale ratio A B C D,
        sampleMark (w (φ n)) marked₁ (p.1 + j * p.2) *
          sampleMark (w (φ n)) marked₂ (p.1 + k * p.2)) /
        ((w (φ n)).scale : ℝ) ^ 2) atTop
      (nhds (sampleMean marked₁ * sampleMean marked₂ * (B - A) * (D - C))) := by
  let q := k - j
  let E := region j k hjk A B C D
  have hq : 0 < q := Nat.sub_pos_of_lt hjk
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hsafe' : E ⊆ Set.Icc (1 : ℝ) ratio ×ˢ Set.Icc 1 ratio := by
    intro z hz
    have hh := hsafe hz
    exact ⟨⟨by linarith [hh.1.1], by linarith [hh.1.2]⟩,
      ⟨by linarith [hh.2.1], by linarith [hh.2.2]⟩⟩
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin q)) (fun r _ =>
    h.discrete_pair_limit hφ q r marked₁ marked₂ E (measurableSet_region j k hjk A B C D)
      (volume_frontier_region j k hjk A B C D) hε hsafe)
  have hdiv := hsum.div_const ((q : ℝ) ^ 2)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hdiv
  have hvol : volume.real E = (q : ℝ) * (B - A) * (D - C) :=
    volume_real_region j k hjk hAB hCD
  have hlimit : ((q : ℝ) * (sampleMean marked₁ * sampleMean marked₂ * volume.real E)) /
      (q : ℝ) ^ 2 = sampleMean marked₁ * sampleMean marked₂ * (B - A) * (D - C) := by
    rw [hvol]
    field_simp
  rw [hlimit] at hdiv
  apply hdiv.congr'
  apply Eventually.of_forall
  intro n
  have hN : 0 < (w (φ n)).scale := by have := (w (φ n)).scale_lower; omega
  have hNR : ((w (φ n)).scale : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs := sum_samplePairs_eq_sum_residueGridPairs hN hjk hA hC hB hD hsafe'
    (fun z => sampleMark (w (φ n)) marked₁ z.1 * sampleMark (w (φ n)) marked₂ z.2)
  dsimp only
  dsimp only at hs
  rw [← Finset.mul_sum, ← hs]
  field_simp

/-- The common rectangle gives every marked or unmarked two-entry sample moment. -/
theorem HalfResidueProfileLimits.sample_correlation_limit {ratio : ℝ} {w : NearFullWindows ratio}
    {φ : ℕ → ℕ} (h : HalfResidueProfileLimits w φ) (hφ : StrictMono φ) (hratio : 2 < ratio)
    {j k : ℕ} (hjk : j < k) (hk : k ≤ 300) (marked₁ marked₂ : Bool) :
    let ε := (ratio - 1) / 4
    Tendsto (fun n =>
      (∑ p ∈ samplePairs (w (φ n)).scale ratio (1 + ε) (1 + 2 * ε) (ε / 1000) (2 * ε / 1000),
        sampleMark (w (φ n)) marked₁ (p.1 + j * p.2) *
          sampleMark (w (φ n)) marked₂ (p.1 + k * p.2)) /
        ((w (φ n)).scale : ℝ) ^ 2) atTop
      (nhds (sampleMean marked₁ * sampleMean marked₂ * ε * (ε / 1000))) := by
  dsimp only
  have he : 0 < (ratio - 1) / 4 := by linarith
  have hsubB : (1 + 2 * ((ratio - 1) / 4)) - (1 + (ratio - 1) / 4) = (ratio - 1) / 4 := by ring
  have hsubD : 2 * ((ratio - 1) / 4) / 1000 - ((ratio - 1) / 4) / 1000 = ((ratio - 1) / 4) / 1000 := by ring
  simpa only [hsubB, hsubD] using h.sample_pair_limit hφ hjk marked₁ marked₂
    (by linarith : 0 ≤ 1 + (ratio - 1) / 4)
    (by linarith : 1 + (ratio - 1) / 4 ≤ 1 + 2 * ((ratio - 1) / 4))
    (by positivity : 0 < ((ratio - 1) / 4) / 1000)
    (by linarith : ((ratio - 1) / 4) / 1000 ≤ 2 * ((ratio - 1) / 4) / 1000)
    (by linarith : 1 + 2 * ((ratio - 1) / 4) ≤ ratio)
    (by linarith : 2 * ((ratio - 1) / 4) / 1000 ≤ ratio)
    he (region_subset_inner (by linarith : 1 < ratio) hjk hk)

/-- The same limit with one marked entry. -/
theorem HalfResidueProfileLimits.sample_marginal_limit {ratio : ℝ} {w : NearFullWindows ratio}
    {φ : ℕ → ℕ} (h : HalfResidueProfileLimits w φ) (hφ : StrictMono φ) (hratio : 2 < ratio)
    {j : ℕ} (hj : j ≤ 300) (marked : Bool) :
    let ε := (ratio - 1) / 4
    Tendsto (fun n =>
      (∑ p ∈ samplePairs (w (φ n)).scale ratio (1 + ε) (1 + 2 * ε) (ε / 1000) (2 * ε / 1000),
        sampleMark (w (φ n)) marked (p.1 + j * p.2)) / ((w (φ n)).scale : ℝ) ^ 2) atTop
      (nhds (sampleMean marked * ε * (ε / 1000))) := by
  by_cases hz : j = 0
  · subst j
    simpa [sampleMark, sampleMean] using
      h.sample_correlation_limit hφ hratio (by decide : 0 < 1) (by decide : 1 ≤ 300) marked false
  · simpa [sampleMark, sampleMean] using
      h.sample_correlation_limit hφ hratio (by omega : 0 < j) hj false marked

/-- The number of sample parameters has the rectangle's area as its limit. -/
theorem HalfResidueProfileLimits.sample_card_limit {ratio : ℝ} {w : NearFullWindows ratio}
    {φ : ℕ → ℕ} (h : HalfResidueProfileLimits w φ) (hφ : StrictMono φ) (hratio : 2 < ratio) :
    let ε := (ratio - 1) / 4
    Tendsto (fun n =>
      ((samplePairs (w (φ n)).scale ratio (1 + ε) (1 + 2 * ε) (ε / 1000) (2 * ε / 1000)).card : ℝ) /
        ((w (φ n)).scale : ℝ) ^ 2) atTop (nhds (ε * (ε / 1000))) := by
  simpa [sampleMark, sampleMean] using
    h.sample_correlation_limit hφ hratio (by decide : 0 < 1) (by decide : 1 ≤ 300) false false

end
end Erdos197Density

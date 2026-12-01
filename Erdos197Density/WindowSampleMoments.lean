import Erdos197Density.WindowSampleObstruction

/-! First and second moments of the actual progression samples. -/

namespace Erdos197Density

open Filter
open scoped Topology

noncomputable section
open Classical

theorem HalfResidueProfileLimits.mark_marginal_limit {ratio : ℝ} {w : NearFullWindows ratio}
    {φ : ℕ → ℕ} (h : HalfResidueProfileLimits w φ) (hφ : StrictMono φ) (hratio : 2 < ratio)
    {j : ℕ} (hj : j ≤ 300) :
    Tendsto (fun n => (∑ p ∈ windowSamples (w (φ n)).scale ratio,
      (w (φ n)).mark (p.1 + p.2 * j)) / ((w (φ n)).scale : ℝ) ^ 2)
      atTop (nhds (windowSampleArea ratio / 2)) := by
  have hh := h.sample_marginal_limit hφ hratio hj true
  simp [sampleMark, sampleMean] at hh
  have he : (2 : ℝ)⁻¹ * ((ratio - 1) / 4) * (((ratio - 1) / 4) / 1000) =
      windowSampleArea ratio / 2 := by dsimp [windowSampleArea]; norm_num; ring
  rw [he] at hh
  simpa only [windowSamples, Nat.mul_comm] using hh

theorem HalfResidueProfileLimits.mark_pair_limit {ratio : ℝ} {w : NearFullWindows ratio}
    {φ : ℕ → ℕ} (h : HalfResidueProfileLimits w φ) (hφ : StrictMono φ) (hratio : 2 < ratio)
    {j k : ℕ} (hjk : j < k) (hk : k ≤ 300) :
    Tendsto (fun n => (∑ p ∈ windowSamples (w (φ n)).scale ratio,
      (w (φ n)).mark (p.1 + p.2 * j) * (w (φ n)).mark (p.1 + p.2 * k)) /
        ((w (φ n)).scale : ℝ) ^ 2) atTop (nhds (windowSampleArea ratio / 4)) := by
  have hh := h.sample_correlation_limit hφ hratio hjk hk true true
  simp [sampleMark, sampleMean] at hh
  have he : (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ * ((ratio - 1) / 4) * (((ratio - 1) / 4) / 1000) =
      windowSampleArea ratio / 4 := by dsimp [windowSampleArea]; norm_num; ring
  rw [he] at hh
  simpa only [windowSamples, Nat.mul_comm] using hh

theorem HalfResidueProfileLimits.parity_sample_second_moment {ratio : ℝ} {w : NearFullWindows ratio}
    {φ : ℕ → ℕ} (h : HalfResidueProfileLimits w φ) (hφ : StrictMono φ) (hratio : 2 < ratio)
    (a : ℕ) (ha : a ≤ 202) :
    Tendsto (fun n => (∑ p ∈ windowSamples (w (φ n)).scale ratio,
      (paritySampleSum (w (φ n)) a p - 25) ^ 2) / ((w (φ n)).scale : ℝ) ^ 2)
      atTop (nhds ((25 / 2 : ℝ) * windowSampleArea ratio)) := by
  let T := fun n => windowSamples (w (φ n)).scale ratio
  let f := fun n (p : ℕ × ℕ) (i : Fin 50) => (w (φ n)).mark (p.1 + p.2 * (a + 2 * i))
  let N := fun n => ((w (φ n)).scale : ℝ)
  have hindex : ∀ i : Fin 50, a + 2 * i ≤ 300 := by intro i; have := i.isLt; omega
  have hsingle : ∀ i : Fin 50, Tendsto (fun n => (∑ p ∈ T n, f n p i) / (N n) ^ 2)
      atTop (nhds (windowSampleArea ratio / 2)) := fun i => h.mark_marginal_limit hφ hratio (hindex i)
  have hpair : ∀ i j : Fin 50, Tendsto (fun n => (∑ p ∈ T n, f n p i * f n p j) / (N n) ^ 2)
      atTop (nhds (if i = j then windowSampleArea ratio / 2 else windowSampleArea ratio / 4)) := by
    intro i j
    by_cases hij : i = j
    · subst j
      have heq : (fun n => (∑ p ∈ T n, f n p i * f n p i) / (N n) ^ 2) =
          (fun n => (∑ p ∈ T n, f n p i) / (N n) ^ 2) := by
        funext n
        congr 1
        apply Finset.sum_congr rfl
        intro p hp
        dsimp [f]
        unfold AnchoredWindow.mark
        split_ifs <;> norm_num
      rw [heq]
      simpa only [ite_true] using hsingle i
    · simp only [hij, ite_false]
      have hne : a + 2 * (i : ℕ) ≠ a + 2 * (j : ℕ) := by
        intro he
        exact hij (Fin.ext (by omega))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h.mark_pair_limit hφ hratio hlt (hindex j)
      · simpa only [f, mul_comm] using h.mark_pair_limit hφ hratio hgt (hindex i)
  have hh := sample_second_moment_limit T f N (windowSampleArea ratio)
    (h.total_sample_ratio_tendsto hφ hratio) hsingle (by
      intro i j
      by_cases hij : i = j <;> simpa only [hij, ite_true, ite_false] using hpair i j)
  have he : (50 : ℝ) * windowSampleArea ratio / 4 = (25 / 2 : ℝ) * windowSampleArea ratio := by ring
  simpa only [T, f, N, paritySampleSum, Fintype.card_fin, Nat.cast_ofNat,
    show (50 : ℝ) / 2 = 25 by norm_num, he] using hh

theorem HalfResidueProfileLimits.sampleVariance_tendsto {ratio : ℝ} {w : NearFullWindows ratio}
    {φ : ℕ → ℕ} (h : HalfResidueProfileLimits w φ) (hφ : StrictMono φ) (hratio : 2 < ratio) :
    Tendsto (fun n => (∑ p ∈ windowSamples (w (φ n)).scale ratio, sampleVariance (w (φ n)) p) /
      ((w (φ n)).scale : ℝ) ^ 2) atTop (nhds (25 * windowSampleArea ratio)) := by
  have heven := h.parity_sample_second_moment hφ hratio 100 (by omega)
  have hodd := h.parity_sample_second_moment hφ hratio 101 (by omega)
  have heq : ∀ n, (∑ p ∈ windowSamples (w (φ n)).scale ratio, sampleVariance (w (φ n)) p) /
      ((w (φ n)).scale : ℝ) ^ 2 =
      (∑ p ∈ windowSamples (w (φ n)).scale ratio, (paritySampleSum (w (φ n)) 100 p - 25) ^ 2) /
        ((w (φ n)).scale : ℝ) ^ 2 +
      (∑ p ∈ windowSamples (w (φ n)).scale ratio, (paritySampleSum (w (φ n)) 101 p - 25) ^ 2) /
        ((w (φ n)).scale : ℝ) ^ 2 := by
    intro n
    simp only [sampleVariance, Finset.sum_add_distrib, add_div]
  have hmass : (25 / 2 : ℝ) * windowSampleArea ratio + (25 / 2 : ℝ) * windowSampleArea ratio =
      25 * windowSampleArea ratio := by ring
  simpa only [← heq, hmass] using heven.add hodd

end
end Erdos197Density

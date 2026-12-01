import Erdos197Density.WindowSampleMoments

/-! The uniform positive density gap for every fixed window ratio above two. -/

namespace Erdos197Density

open Filter
open scoped Topology

theorem HalfResidueProfileLimits.false {ratio : ℝ} {w : NearFullWindows ratio}
    {φ : ℕ → ℕ} (h : HalfResidueProfileLimits w φ) (hφ : StrictMono φ) (hratio : 2 < ratio) : False := by
  classical
  have hgood := (h.complete_sample_ratio_tendsto hφ hratio).const_mul (625 : ℝ)
  have hvariance := h.sampleVariance_tendsto hφ hratio
  have hpoint : ∀ n, (625 : ℝ) *
      ((((windowSamples (w (φ n)).scale ratio).filter
        (fun (p : ℕ × ℕ) => completeRow (w (φ n)).points p.1 p.2 100)).card : ℝ) / ((w (φ n)).scale : ℝ) ^ 2) ≤
      (∑ p ∈ windowSamples (w (φ n)).scale ratio, sampleVariance (w (φ n)) p) /
        ((w (φ n)).scale : ℝ) ^ 2 := by
    intro n
    have hh := div_le_div_of_nonneg_right ((w (φ n)).sum_sampleVariance_lower (by linarith))
      (sq_nonneg (((w (φ n)).scale : ℝ)))
    simpa only [mul_div_assoc] using hh
  have hh := le_of_tendsto_of_tendsto hgood hvariance (Eventually.of_forall hpoint)
  have harea := windowSampleArea_pos (by linarith : 1 < ratio)
  nlinarith only [hh, harea]

theorem window_density_gap : WindowStatement := by
  by_contra hneg
  obtain ⟨ratio, hratio, ⟨w⟩⟩ := nearFullWindows_of_not_window hneg
  obtain ⟨φ, hφ, hhalf⟩ := w.exists_half_residue_profiles hratio
  exact hhalf.false hφ hratio

end Erdos197Density

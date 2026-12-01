import Erdos197Density.WindowSampleDomain
import Erdos197Density.WindowCorrelation
import Erdos197Density.WindowSecondMoment

/-! Complete samples force a second-moment lower bound. -/

namespace Erdos197Density

open Filter
open scoped Topology

noncomputable section
open Classical

def paritySampleSum {ratio : ℝ} {i : ℕ} (w : AnchoredWindow ratio i) (a : ℕ) (p : ℕ × ℕ) : ℝ :=
  ∑ j : Fin 50, w.mark (p.1 + p.2 * (a + 2 * j))

def sampleVariance {ratio : ℝ} {i : ℕ} (w : AnchoredWindow ratio i) (p : ℕ × ℕ) : ℝ :=
  (paritySampleSum w 100 p - 25) ^ 2 + (paritySampleSum w 101 p - 25) ^ 2

theorem sampleVariance_nonneg {ratio : ℝ} {i : ℕ} (w : AnchoredWindow ratio i) (p : ℕ × ℕ) :
    0 ≤ sampleVariance w p := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem AnchoredWindow.sampleVariance_lower {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) (hratio : 1 < ratio) {p : ℕ × ℕ}
    (hp : p ∈ windowSamples w.scale ratio) (hcomplete : completeRow w.points p.1 p.2 100) :
    (25 : ℝ) ^ 2 ≤ sampleVariance w p := by
  have hN : 0 < w.scale := by have := w.scale_lower; omega
  have hd := windowSamples_step_pos hratio hN hp
  have hfull : Set.Icc 0 300 ⊆ ((fun j => p.1 + p.2 * j) ⁻¹' w.points) := by
    intro j hj
    exact hcomplete j (by have := hj.2; omega)
  have hmark : ∀ j, j ≤ 300 → w.mark (p.1 + p.2 * j) =
      if w.rank (p.1 + p.2 * j) < w.halfCut then 1 else 0 := by
    intro j hj
    have hb := windowSamples_progression_bounds hratio hN hp hj
    have hjS := hcomplete j (by omega)
    have hjE : p.1 + p.2 * j ∈ w.entries := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hb, hjS⟩
    simp only [AnchoredWindow.mark, hjE, true_and]
  exact interior_parity_sum_second_moment (w.admissible.affine p.1 p.2 hd) hfull w.halfCut
    (fun j => w.mark (p.1 + p.2 * j)) hmark

theorem AnchoredWindow.sum_sampleVariance_lower {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) (hratio : 1 < ratio) :
    (625 : ℝ) * ((windowSamples w.scale ratio).filter
      (fun p => completeRow w.points p.1 p.2 100)).card ≤
        ∑ p ∈ windowSamples w.scale ratio, sampleVariance w p := by
  have hpoint : ∀ p ∈ windowSamples w.scale ratio,
      (if completeRow w.points p.1 p.2 100 then (625 : ℝ) else 0) ≤ sampleVariance w p := by
    intro p hp
    by_cases hc : completeRow w.points p.1 p.2 100
    · simpa only [hc, ite_true, show (25 : ℝ) ^ 2 = 625 by norm_num] using w.sampleVariance_lower hratio hp hc
    · simpa only [hc, ite_false] using sampleVariance_nonneg w p
  have hs := Finset.sum_le_sum hpoint
  simpa only [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, nsmul_eq_mul, add_zero,
    mul_comm, zero_mul] using hs

theorem NearFullWindows.incomplete_sample_ratio_tendsto {ratio : ℝ}
    (w : NearFullWindows ratio) {φ : ℕ → ℕ} (hφ : StrictMono φ) (hratio : 1 < ratio) :
    Tendsto (fun n => (((windowSamples (w (φ n)).scale ratio).filter
      (fun p => ¬ completeRow (w (φ n)).points p.1 p.2 100)).card : ℝ) / ((w (φ n)).scale : ℝ) ^ 2)
      atTop (nhds 0) := by
  let N := fun n => (w (φ n)).scale
  let K := fun n => ⌊(N n : ℝ) * ratio⌋₊ + 1
  let H := fun n => (missingCount (w (φ n)).points (N n) ⌊ratio * N n⌋₊ : ℝ)
  have hscale : Tendsto (fun n => (N n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (w.scale_tendsto.comp hφ.tendsto_atTop)
  have hfloor : Tendsto (fun n => (⌊(N n : ℝ) * ratio⌋₊ : ℝ) / N n) atTop (nhds ratio) := by
    simpa only [Nat.cast_one, mul_one, one_mul, div_one] using
      w.scaled_floor_tendsto hφ (q := 1) (by omega) (by linarith : 0 ≤ ratio)
  have hK : Tendsto (fun n => (K n : ℝ) / N n) atTop (nhds ratio) := by
    simpa only [K, Nat.cast_add, Nat.cast_one, add_div, add_zero] using
      hfloor.add (hscale.const_div_atTop 1)
  have hH : Tendsto (fun n => H n / N n) atTop (nhds 0) :=
    w.missing_ratio_tendsto.comp hφ.tendsto_atTop
  have hbound : Tendsto (fun n => (K n : ℝ) * (301 * H n) / (N n : ℝ) ^ 2) atTop (nhds 0) := by
    have heq : (fun n => (K n : ℝ) * (301 * H n) / (N n : ℝ) ^ 2) =
        (fun n => 301 * (((K n : ℝ) / N n) * (H n / N n))) := by
      funext n
      simp only [pow_two, div_eq_mul_inv, mul_inv_rev]
      ring
    rw [heq]
    simpa only [mul_zero] using (hK.mul hH).const_mul 301
  apply squeeze_zero (fun _ => by positivity) _ hbound
  intro n
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hn := (w (φ n)).incomplete_window_samples_le hratio
  change _ ≤ (K n : ℝ) * (301 * H n)
  dsimp [K, H, N]
  exact_mod_cast hn

theorem HalfResidueProfileLimits.total_sample_ratio_tendsto {ratio : ℝ} {w : NearFullWindows ratio}
    {φ : ℕ → ℕ} (h : HalfResidueProfileLimits w φ) (hφ : StrictMono φ) (hratio : 2 < ratio) :
    Tendsto (fun n => ((windowSamples (w (φ n)).scale ratio).card : ℝ) /
      ((w (φ n)).scale : ℝ) ^ 2) atTop (nhds (windowSampleArea ratio)) := by
  have hh := h.sample_card_limit hφ hratio
  have harea : (ratio - 1) / 4 * (((ratio - 1) / 4) / 1000) = windowSampleArea ratio := by
    dsimp [windowSampleArea]
    ring
  dsimp only at hh
  rw [harea] at hh
  exact hh

theorem HalfResidueProfileLimits.complete_sample_ratio_tendsto {ratio : ℝ} {w : NearFullWindows ratio}
    {φ : ℕ → ℕ} (h : HalfResidueProfileLimits w φ) (hφ : StrictMono φ) (hratio : 2 < ratio) :
    Tendsto (fun n => (((windowSamples (w (φ n)).scale ratio).filter
      (fun p => completeRow (w (φ n)).points p.1 p.2 100)).card : ℝ) / ((w (φ n)).scale : ℝ) ^ 2)
      atTop (nhds (windowSampleArea ratio)) := by
  have htotal := h.total_sample_ratio_tendsto hφ hratio
  have hbad := w.incomplete_sample_ratio_tendsto hφ (by linarith : 1 < ratio)
  have heq : (fun n => (((windowSamples (w (φ n)).scale ratio).filter
      (fun p => completeRow (w (φ n)).points p.1 p.2 100)).card : ℝ) / ((w (φ n)).scale : ℝ) ^ 2) =
      (fun n => ((windowSamples (w (φ n)).scale ratio).card : ℝ) / ((w (φ n)).scale : ℝ) ^ 2 -
        (((windowSamples (w (φ n)).scale ratio).filter
          (fun p => ¬ completeRow (w (φ n)).points p.1 p.2 100)).card : ℝ) / ((w (φ n)).scale : ℝ) ^ 2) := by
    funext n
    have hc := Finset.card_filter_add_card_filter_not
      (s := windowSamples (w (φ n)).scale ratio)
      (p := fun p : ℕ × ℕ => completeRow (w (φ n)).points p.1 p.2 100)
    have hcr : (((windowSamples (w (φ n)).scale ratio).filter
        (fun p => completeRow (w (φ n)).points p.1 p.2 100)).card : ℝ) +
        (((windowSamples (w (φ n)).scale ratio).filter
          (fun p => ¬ completeRow (w (φ n)).points p.1 p.2 100)).card : ℝ) =
        (windowSamples (w (φ n)).scale ratio).card := by exact_mod_cast hc
    rw [← hcr, add_div]
    ring
  rw [heq]
  simpa only [sub_zero] using htotal.sub hbad

end
end Erdos197Density

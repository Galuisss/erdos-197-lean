import Erdos197Density.WindowSampleGrid
import Erdos197Density.WindowSampling

/-! The fixed rectangle of progression samples and its incomplete rows. -/

namespace Erdos197Density

open Filter
open scoped Topology

noncomputable section
open Classical

def windowSamples (N : ℕ) (ratio : ℝ) : Finset (ℕ × ℕ) :=
  let ε := (ratio - 1) / 4
  WindowAffineGeometry.samplePairs N ratio (1 + ε) (1 + 2 * ε) (ε / 1000) (2 * ε / 1000)

def windowSampleArea (ratio : ℝ) : ℝ := ((ratio - 1) / 4) ^ 2 / 1000

theorem windowSampleArea_pos {ratio : ℝ} (hratio : 1 < ratio) : 0 < windowSampleArea ratio := by
  dsimp [windowSampleArea]
  positivity

theorem windowSamples_step_pos {N : ℕ} {ratio : ℝ} (hratio : 1 < ratio) (hN : 0 < N)
    {p : ℕ × ℕ} (hp : p ∈ windowSamples N ratio) : 0 < p.2 := by
  have hrect := (Finset.mem_filter.mp hp).2
  have hε : 0 < (ratio - 1) / 4 := by linarith
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : (0 : ℝ) < (p.2 : ℝ) / N := lt_of_lt_of_le (by positivity) hrect.2.1
  exact_mod_cast (div_pos_iff_of_pos_right hNR).mp hd

theorem windowSamples_progression_bounds {N : ℕ} {ratio : ℝ} (hratio : 1 < ratio) (hN : 0 < N)
    {p : ℕ × ℕ} (hp : p ∈ windowSamples N ratio) {j : ℕ} (hj : j ≤ 300) :
    N ≤ p.1 + p.2 * j ∧ p.1 + p.2 * j ≤ ⌊ratio * N⌋₊ := by
  have hrect := (Finset.mem_filter.mp hp).2
  have hε : 0 < (ratio - 1) / 4 := by linarith
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hjR : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hj300 : (j : ℝ) ≤ 300 := by exact_mod_cast hj
  have hd : (0 : ℝ) ≤ (p.2 : ℝ) / N := by positivity
  have hmlo := mul_nonneg hjR hd
  have hmhi := mul_le_mul_of_nonneg_right hj300 hd
  have he : ((p.1 + p.2 * j : ℕ) : ℝ) / N = (p.1 : ℝ) / N + j * ((p.2 : ℝ) / N) := by
    push_cast
    ring
  have hlo : (1 : ℝ) ≤ ((p.1 + p.2 * j : ℕ) : ℝ) / N := by
    rw [he]
    linarith [hrect.1.1]
  have hhi : ((p.1 + p.2 * j : ℕ) : ℝ) / N ≤ ratio := by
    rw [he]
    linarith [hrect.1.2, hrect.2.2]
  constructor
  · have hh := (le_div_iff₀ hNR).mp hlo
    have hh' : (N : ℝ) ≤ (p.1 + p.2 * j : ℕ) := by simpa only [one_mul] using hh
    exact_mod_cast hh'
  · apply Nat.le_floor
    exact (div_le_iff₀ hNR).mp hhi

theorem AnchoredWindow.incomplete_window_samples_le {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) (hratio : 1 < ratio) :
    ((windowSamples w.scale ratio).filter (fun p => ¬ completeRow w.points p.1 p.2 100)).card ≤
      (⌊(w.scale : ℝ) * ratio⌋₊ + 1) *
        (301 * missingCount w.points w.scale ⌊ratio * w.scale⌋₊) := by
  let K := ⌊(w.scale : ℝ) * ratio⌋₊ + 1
  let T := windowSamples w.scale ratio
  let X := Finset.range K
  let starts := fun d => X.filter (fun x => (x, d) ∈ T)
  let bad := fun d => (starts d).filter (fun x => ¬ completeRow w.points x d 100)
  let H := (Finset.Icc w.scale ⌊ratio * w.scale⌋₊).filter (· ∈ positiveComplement w.points)
  have hN : 0 < w.scale := by have := w.scale_lower; omega
  have hH : H.card = missingCount w.points w.scale ⌊ratio * w.scale⌋₊ := by
    simp only [H, missingCount, intervalCount, max_eq_right (by omega : 1 ≤ w.scale)]
  have hfiber : ∀ d, (bad d).card ≤ 301 * H.card := by
    intro d
    apply incomplete_rows_le_holes w.points (starts d) H d 100
    intro x hx j hj hnot
    have hxT := (Finset.mem_filter.mp hx).2
    have hb := windowSamples_progression_bounds hratio hN hxT (by omega : j ≤ 300)
    dsimp only at hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hb,
      ⟨by change 1 ≤ x + d * j; omega, hnot⟩⟩
  have hsub : T.filter (fun p => ¬ completeRow w.points p.1 p.2 100) ⊆
      X.biUnion (fun d => (bad d).image (fun x => (x, d))) := by
    intro p hp
    obtain ⟨hpT, hpbad⟩ := Finset.mem_filter.mp hp
    have hpbox := Finset.mem_product.mp (Finset.mem_filter.mp hpT).1
    apply Finset.mem_biUnion.mpr
    refine ⟨p.2, hpbox.2, Finset.mem_image.mpr ?_⟩
    refine ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpbox.1, hpT⟩, hpbad⟩, ?_⟩
    exact Prod.eta p
  calc
    _ ≤ (X.biUnion (fun d => (bad d).image (fun x => (x, d)))).card := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ X, ((bad d).image (fun x => (x, d))).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ X, 301 * H.card := Finset.sum_le_sum (fun d _ => Finset.card_image_le.trans (hfiber d))
    _ = K * (301 * H.card) := by simp [X]
    _ = _ := by rw [hH]

end
end Erdos197Density

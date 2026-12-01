import Erdos197Density.WindowCells
import Erdos197Density.WindowReflection
import Erdos197Density.WindowLimits

/-! Discrete counts represented by residue-profile cells. -/

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

noncomputable section
open Classical

theorem AnchoredWindow.residue_grid_sum_eq_card {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) {q r : ℕ} (hq : 0 < q) (hr : r < q) (A B : ℕ) :
    (∑ k ∈ Finset.Ico A B, w.mark (q * k + r)) =
      (((Finset.Ico (q * A + r) (q * B + r)).filter
        (fun n => n % q = r ∧ n ∈ w.entries ∧ w.rank n < w.halfCut)).card : ℝ) := by
  classical
  unfold AnchoredWindow.mark
  rw [Finset.sum_boole]
  apply congrArg (fun n : ℕ => (n : ℝ))
  apply Finset.card_bij (fun k _ => q * k + r)
  · intro k hk
    obtain ⟨hk, hke, hkc⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
    have hlo := Nat.mul_le_mul_left q hk₁
    have hhi := Nat.mul_lt_mul_of_pos_left hk₂ hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      by simp [Nat.add_mod, Nat.mod_eq_of_lt hr], hke, hkc⟩
  · intro k _hk l _hl he
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel he)
  · intro n hn
    obtain ⟨hn, hnr, hne, hnc⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ico.mp hn
    have heq : q * (n / q) + r = n := by
      have he := Nat.mod_add_div n q
      rw [hnr] at he
      omega
    have hk₁ : A ≤ n / q := by nlinarith
    have hk₂ : n / q < B := by nlinarith
    refine ⟨n / q, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk₁, hk₂⟩, ?_⟩, heq⟩
    simpa only [heq] using And.intro hne hnc

theorem AnchoredWindow.residue_grid_prefix_count_eq {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) {q r : ℕ} (hq : 0 < q) (hr : r < q) (A B : ℕ)
    (hleft : w.scale ≤ q * A + r) (hright : q * B + r ≤ ⌊ratio * w.scale⌋₊ + 1) :
    (((Finset.Ico (q * A + r) (q * B + r)).filter
      (fun n => n % q = r ∧ n ∈ w.points ∧ w.rank n < w.halfCut)).card : ℝ) =
      ∑ k ∈ Finset.Ico A B, w.mark (q * k + r) := by
  classical
  rw [w.residue_grid_sum_eq_card hq hr]
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
  apply Finset.filter_congr
  intro n hn
  obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ico.mp hn
  have hnlo : w.scale ≤ n := by omega
  have hnhi : n ≤ ⌊ratio * w.scale⌋₊ := by omega
  simp only [entries, Finset.mem_filter, Finset.mem_Icc, hnlo, hnhi, and_self, true_and]

theorem NearFullWindows.scaled_floor_tendsto {ratio : ℝ} (w : NearFullWindows ratio)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n => (q : ℝ) * ⌊((w (φ n)).scale : ℝ) * a / q⌋₊ /
      (w (φ n)).scale) atTop (nhds a) := by
  have hscale : Tendsto (fun n => ((w (φ n)).scale : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (w.scale_tendsto.comp hφ.tendsto_atTop)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero (fun _ => abs_nonneg _) _ (hscale.const_div_atTop (q : ℝ))
  intro n
  have hN : 0 < (w (φ n)).scale := by have := (w (φ n)).scale_lower; omega
  have hc := (floor_scaled_eq_iff hN hq ha).mp
    (show ⌊((w (φ n)).scale : ℝ) * a / q⌋₊ = ⌊((w (φ n)).scale : ℝ) * a / q⌋₊ from rfl)
  rw [abs_of_nonpos (by linarith [hc.1])]
  have he : (q : ℝ) * ((⌊((w (φ n)).scale : ℝ) * a / q⌋₊ : ℝ) + 1) /
      (w (φ n)).scale =
      (q : ℝ) * ⌊((w (φ n)).scale : ℝ) * a / q⌋₊ / (w (φ n)).scale +
        (q : ℝ) / (w (φ n)).scale := by ring
  linarith [hc.2]

/-- Discrete grid sums converge when their rescaled endpoints converge. -/
theorem NearFullWindows.residue_grid_moving_counts_tendsto {ratio : ℝ}
    (w : NearFullWindows ratio) (φ : ℕ → ℕ) {q : ℕ} (hq : 0 < q) (r : ℕ)
    {a b mass : ℝ} (hab : a ≤ b)
    (hlim : Tendsto (fun n => ∫ t in Set.Ico a b, (w (φ n)).residueProfile q r t)
      atTop (nhds mass))
    (left right : ℕ → ℕ) (horder : ∀ n, left n ≤ right n)
    (hleft : Tendsto (fun n => (q : ℝ) * left n / (w (φ n)).scale) atTop (nhds a))
    (hright : Tendsto (fun n => (q : ℝ) * right n / (w (φ n)).scale) atTop (nhds b)) :
    Tendsto (fun n => ((q : ℝ) / (w (φ n)).scale) *
      ∑ k ∈ Finset.Ico (left n) (right n), (w (φ n)).mark (q * k + r))
      atTop (nhds mass) := by
  have hinterval := w.residueProfile_integral_moving_endpoints φ q r hab hlim
    (fun n => (q : ℝ) * left n / (w (φ n)).scale)
    (fun n => (q : ℝ) * right n / (w (φ n)).scale) hleft hright (fun n => by
      have hN : (0 : ℝ) < (w (φ n)).scale := by
        exact_mod_cast (show 0 < (w (φ n)).scale from by have := (w (φ n)).scale_lower; omega)
      gcongr
      exact horder n)
  have heq : ∀ n,
      (∫ t in Set.Ico ((q : ℝ) * left n / (w (φ n)).scale)
        ((q : ℝ) * right n / (w (φ n)).scale), (w (φ n)).residueProfile q r t) =
      ((q : ℝ) / (w (φ n)).scale) *
        ∑ k ∈ Finset.Ico (left n) (right n), (w (φ n)).mark (q * k + r) := by
    intro n
    simpa only [Nat.add_sub_of_le (horder n)] using
      (w (φ n)).residueProfile_integral_cells hq r (left n) (right n - left n)
  simpa only [heq] using hinterval

end
end Erdos197Density

import Erdos197Density.WindowCounts

/-! Total mass of the half-prefix profile. -/

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

theorem AnchoredWindow.upper_ge_scale {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) (hratio : 1 ≤ ratio) : w.scale ≤ ⌊ratio * w.scale⌋₊ := by
  apply Nat.le_floor
  nlinarith [show (0 : ℝ) ≤ w.scale from Nat.cast_nonneg _]

theorem AnchoredWindow.entries_add_missing {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) (hratio : 1 ≤ ratio) :
    w.entries.card + missingCount w.points w.scale ⌊ratio * w.scale⌋₊ + w.scale =
      ⌊ratio * w.scale⌋₊ + 1 := by
  have hN : 1 ≤ w.scale := by have := w.scale_lower; omega
  have he : w.entries.card = intervalCount w.points w.scale ⌊ratio * w.scale⌋₊ := by
    simp only [AnchoredWindow.entries, intervalCount, max_eq_right hN]
  have hc := intervalCount_add_missingCount w.points w.scale ⌊ratio * w.scale⌋₊
  rw [← he, max_eq_right hN] at hc
  have := w.upper_ge_scale hratio
  omega

theorem NearFullWindows.entries_ratio_tendsto {ratio : ℝ}
    (w : NearFullWindows ratio) (hratio : 1 ≤ ratio) :
    Tendsto (fun n => ((w n).entries.card : ℝ) / (w n).scale) atTop (nhds (ratio - 1)) := by
  have hscale : Tendsto (fun n => ((w n).scale : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp w.scale_tendsto
  have hfloor : Tendsto (fun n => (⌊ratio * (w n).scale⌋₊ : ℝ) / (w n).scale)
      atTop (nhds ratio) := by
    simpa only [Function.id_def, Nat.cast_one, mul_one, one_mul, div_one, mul_comm] using
      w.scaled_floor_tendsto strictMono_id (q := 1) (by omega) (by linarith : 0 ≤ ratio)
  have hlim := ((hfloor.add (hscale.const_div_atTop 1)).sub
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1))).sub w.missing_ratio_tendsto
  have heq : (fun n => (⌊ratio * (w n).scale⌋₊ : ℝ) / (w n).scale + 1 / (w n).scale - 1 -
      (missingCount (w n).points (w n).scale ⌊ratio * (w n).scale⌋₊ : ℝ) / (w n).scale) =
      (fun n => ((w n).entries.card : ℝ) / (w n).scale) := by
    funext n
    have hN : (0 : ℝ) < (w n).scale := by
      exact_mod_cast (show 0 < (w n).scale from by have := (w n).scale_lower; omega)
    have hc : ((w n).entries.card : ℝ) +
        missingCount (w n).points (w n).scale ⌊ratio * (w n).scale⌋₊ + (w n).scale =
        ⌊ratio * (w n).scale⌋₊ + 1 := by exact_mod_cast (w n).entries_add_missing hratio
    field_simp
    nlinarith only [hc]
  simpa only [heq, add_zero, sub_zero] using hlim

theorem NearFullWindows.half_entries_ratio_tendsto {ratio : ℝ}
    (w : NearFullWindows ratio) (hratio : 1 ≤ ratio) :
    Tendsto (fun n => (((w n).entries.card / 2 : ℕ) : ℝ) / (w n).scale)
      atTop (nhds ((ratio - 1) / 2)) := by
  have hscale : Tendsto (fun n => ((w n).scale : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp w.scale_tendsto
  have hrem : Tendsto (fun n => (((w n).entries.card % 2 : ℕ) : ℝ) / (w n).scale)
      atTop (nhds 0) := by
    apply squeeze_zero (fun _ => by positivity) _ (hscale.const_div_atTop 1)
    intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (show (w n).entries.card % 2 ≤ 1 from by omega)
  have hlim := ((w.entries_ratio_tendsto hratio).sub hrem).div_const 2
  have heq : (fun n => (((w n).entries.card : ℝ) / (w n).scale -
      (((w n).entries.card % 2 : ℕ) : ℝ) / (w n).scale) / 2) =
      (fun n => (((w n).entries.card / 2 : ℕ) : ℝ) / (w n).scale) := by
    funext n
    have hN : (0 : ℝ) < (w n).scale := by
      exact_mod_cast (show 0 < (w n).scale from by have := (w n).scale_lower; omega)
    have hc : (((w n).entries.card % 2 : ℕ) : ℝ) +
        2 * (((w n).entries.card / 2 : ℕ) : ℝ) = (w n).entries.card := by
      exact_mod_cast Nat.mod_add_div (w n).entries.card 2
    field_simp
    nlinarith only [hc]
  simpa only [heq, sub_zero] using hlim

theorem AnchoredWindow.half_profile_integral {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) (hratio : 1 ≤ ratio) :
    (∫ t in Set.Ico 1 ((⌊ratio * w.scale⌋₊ + 1 : ℕ) / (w.scale : ℝ)),
      w.residueProfile 1 0 t) = ((w.entries.card / 2 : ℕ) : ℝ) / w.scale := by
  classical
  have hN : (0 : ℝ) < w.scale := by
    exact_mod_cast (show 0 < w.scale from by have := w.scale_lower; omega)
  have hup : w.scale ≤ ⌊ratio * w.scale⌋₊ + 1 := by have := w.upper_ge_scale hratio; omega
  have hsum : (∑ j ∈ Finset.Ico w.scale (⌊ratio * w.scale⌋₊ + 1), w.mark j) =
      ((w.entries.card / 2 : ℕ) : ℝ) := by
    unfold AnchoredWindow.mark
    rw [Finset.sum_boole]
    have he : (Finset.Ico w.scale (⌊ratio * w.scale⌋₊ + 1)).filter
        (fun j => j ∈ w.entries ∧ w.rank j < w.halfCut) =
        w.entries.filter (fun j => w.rank j < w.halfCut) := by
      ext j
      simp only [Finset.mem_filter]
      constructor
      · exact fun hj => hj.2
      · intro hj
        have hjI := Finset.mem_Icc.mp (Finset.mem_filter.mp hj.1).1
        exact ⟨Finset.mem_Ico.mpr ⟨hjI.1, by omega⟩, hj⟩
    rw [he, w.halfCut_spec]
  have hc := w.residueProfile_integral_cells (q := 1) (by omega) 0 w.scale
    (⌊ratio * w.scale⌋₊ + 1 - w.scale)
  simpa only [Nat.add_sub_of_le hup, Nat.cast_one, one_mul, add_zero, hsum, div_self hN.ne',
    one_div_mul_eq_div] using hc

theorem NearFullWindows.half_profile_total_mass {ratio : ℝ} (w : NearFullWindows ratio)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hratio : 1 ≤ ratio) (mass : ℝ)
    (hlim : Tendsto (fun n => ∫ t in Set.Ico 1 ratio, (w (φ n)).residueProfile 1 0 t)
      atTop (nhds mass)) : mass = (ratio - 1) / 2 := by
  have hscale : Tendsto (fun n => ((w (φ n)).scale : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (w.scale_tendsto.comp hφ.tendsto_atTop)
  have hfloor : Tendsto (fun n => (⌊ratio * (w (φ n)).scale⌋₊ : ℝ) / (w (φ n)).scale)
      atTop (nhds ratio) := by
    simpa only [Nat.cast_one, mul_one, one_mul, div_one, mul_comm] using
      w.scaled_floor_tendsto hφ (q := 1) (by omega) (by linarith : 0 ≤ ratio)
  have hupper : Tendsto (fun n => ((⌊ratio * (w (φ n)).scale⌋₊ + 1 : ℕ) : ℝ) /
      (w (φ n)).scale) atTop (nhds ratio) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using
      hfloor.add (hscale.const_div_atTop 1)
  have horder : ∀ n, (1 : ℝ) ≤ ((⌊ratio * (w (φ n)).scale⌋₊ + 1 : ℕ) : ℝ) /
      (w (φ n)).scale := by
    intro n
    have hN : (0 : ℝ) < (w (φ n)).scale := by
      exact_mod_cast (show 0 < (w (φ n)).scale from by have := (w (φ n)).scale_lower; omega)
    apply (one_le_div hN).mpr
    exact_mod_cast (show (w (φ n)).scale ≤ ⌊ratio * (w (φ n)).scale⌋₊ + 1 from by
      have := (w (φ n)).upper_ge_scale hratio; omega)
  have hmove := w.residueProfile_integral_moving_endpoints φ 1 0 hratio hlim
    (fun _ => 1) (fun n => ((⌊ratio * (w (φ n)).scale⌋₊ + 1 : ℕ) : ℝ) / (w (φ n)).scale)
    tendsto_const_nhds hupper horder
  have heq : ∀ n, (∫ t in Set.Ico 1
      (((⌊ratio * (w (φ n)).scale⌋₊ + 1 : ℕ) : ℝ) / (w (φ n)).scale),
        (w (φ n)).residueProfile 1 0 t) =
      (((w (φ n)).entries.card / 2 : ℕ) : ℝ) / (w (φ n)).scale :=
    fun n => (w (φ n)).half_profile_integral hratio
  have hmass : Tendsto (fun n => (((w (φ n)).entries.card / 2 : ℕ) : ℝ) /
      (w (φ n)).scale) atTop (nhds mass) := by simpa only [heq] using hmove
  exact tendsto_nhds_unique hmass ((w.half_entries_ratio_tendsto hratio).comp hφ.tendsto_atTop)

end Erdos197Density

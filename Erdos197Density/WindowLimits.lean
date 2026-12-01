import Erdos197Density.WindowCells

/-! Common profile limits with stabilized anchor residues. -/

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

theorem integral_restricted_window_Ico (f : ℝ → ℝ) {ratio a b : ℝ}
    (ha : 1 ≤ a) (hb : b ≤ ratio) :
    (∫ t in Set.Ico a b, f t ∂volume.restrict (Set.Icc 1 ratio)) =
      ∫ t in Set.Ico a b, f t := by
  have hsub : Set.Ico a b ⊆ Set.Icc 1 ratio := by
    intro t ht
    exact ⟨ha.trans ht.1, ht.2.le.trans hb⟩
  rw [Measure.restrict_restrict measurableSet_Ico, Set.inter_eq_left.mpr hsub]

/-- The profile subsequence can also stabilize the anchor at every fixed modulus. -/
theorem NearFullWindows.exists_stable_residue_profiles {ratio : ℝ} (w : NearFullWindows ratio) :
    ∃ g : ℕ × ℕ → ℝ → ℝ, (∀ qr, Measurable (g qr)) ∧
      (∀ qr, ∀ᵐ t ∂volume.restrict (Set.Icc 1 ratio), 0 ≤ g qr t ∧ g qr t ≤ 1) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ q, ∃ r, r < q + 1 ∧ ∀ᶠ n in atTop, (w (φ n)).anchor % (q + 1) = r) ∧
        ∀ (qr : ℕ × ℕ) (s : Set ℝ), MeasurableSet s →
          Tendsto (fun n => ∫ t in s, (w (φ n)).residueProfile qr.1 qr.2 t
            ∂volume.restrict (Set.Icc 1 ratio)) atTop
            (nhds (∫ t in s, g qr t ∂volume.restrict (Set.Icc 1 ratio))) := by
  obtain ⟨g, hg, hunit, φ, hφ, hlim⟩ := w.exists_residue_profiles
  let A : ℕ → ∀ q : ℕ, Fin (q + 1) := fun n q =>
    ⟨(w (φ n)).anchor % (q + 1), Nat.mod_lt _ (by omega)⟩
  obtain ⟨a, ψ, hψ, hψlim⟩ := SeqCompactSpace.tendsto_subseq A
  refine ⟨g, hg, hunit, φ ∘ ψ, hφ.comp hψ, ?_, ?_⟩
  · intro q
    refine ⟨(a q).val, (a q).isLt, ?_⟩
    have hcoord := ((continuous_apply q).tendsto a).comp hψlim
    have hevent : ∀ᶠ n in atTop, A (ψ n) q ∈ ({a q} : Set (Fin (q + 1))) :=
      hcoord.eventually ((isOpen_discrete _).mem_nhds (by simp))
    filter_upwards [hevent] with n hn
    exact congrArg Fin.val (Set.mem_singleton_iff.mp hn)
  · intro qr s hs
    exact (hlim qr s hs).comp hψ.tendsto_atTop

/-- An integral limit is also the limit of its normalized discrete residue sums. -/
theorem NearFullWindows.residue_grid_counts_tendsto {ratio : ℝ}
    (w : NearFullWindows ratio) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {q : ℕ} (hq : 0 < q) (r : ℕ) {a b mass : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hlim : Tendsto (fun n => ∫ t in Set.Ico a b, (w (φ n)).residueProfile q r t)
      atTop (nhds mass)) :
    Tendsto (fun n =>
      ((q : ℝ) / (w (φ n)).scale) *
        ∑ k ∈ Finset.Ico ⌊((w (φ n)).scale : ℝ) * a / q⌋₊
          ⌊((w (φ n)).scale : ℝ) * b / q⌋₊, (w (φ n)).mark (q * k + r))
      atTop (nhds mass) := by
  let I := fun n => ∫ t in Set.Ico a b, (w (φ n)).residueProfile q r t
  let C := fun n =>
    ((q : ℝ) / (w (φ n)).scale) *
      ∑ k ∈ Finset.Ico ⌊((w (φ n)).scale : ℝ) * a / q⌋₊
        ⌊((w (φ n)).scale : ℝ) * b / q⌋₊, (w (φ n)).mark (q * k + r)
  have hscale : Tendsto (fun n => ((w (φ n)).scale : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (w.scale_tendsto.comp hφ.tendsto_atTop)
  have hbound : Tendsto (fun n => 2 * ((q : ℝ) / (w (φ n)).scale)) atTop (nhds 0) := by
    have he : (fun n => 2 * ((q : ℝ) / (w (φ n)).scale)) =
        (fun n => (2 * (q : ℝ)) / (w (φ n)).scale) := by funext n; ring
    rw [he]
    exact hscale.const_div_atTop (2 * (q : ℝ))
  have hdiff : Tendsto (fun n => I n - C n) atTop (nhds 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs]
    exact squeeze_zero (fun n => abs_nonneg (I n - C n))
      (fun n => (w (φ n)).residueProfile_integral_grid_error hq r ha hab) hbound
  have heq : (fun n => I n - (I n - C n)) = C := by funext n; ring
  have hlimI : Tendsto I atTop (nhds mass) := hlim
  simpa only [heq, sub_zero] using hlimI.sub hdiff

/-- Bounded profile integrals keep the same limit when both interval endpoints converge. -/
theorem NearFullWindows.residueProfile_integral_moving_endpoints {ratio : ℝ}
    (w : NearFullWindows ratio) (φ : ℕ → ℕ) (q r : ℕ) {a b mass : ℝ}
    (hab : a ≤ b)
    (hlim : Tendsto (fun n => ∫ t in Set.Ico a b, (w (φ n)).residueProfile q r t)
      atTop (nhds mass))
    (left right : ℕ → ℝ) (hleft : Tendsto left atTop (nhds a))
    (hright : Tendsto right atTop (nhds b)) (horder : ∀ n, left n ≤ right n) :
    Tendsto (fun n => ∫ t in Set.Ico (left n) (right n), (w (φ n)).residueProfile q r t)
      atTop (nhds mass) := by
  let I := fun n => ∫ t in Set.Ico (left n) (right n), (w (φ n)).residueProfile q r t
  let J := fun n => ∫ t in Set.Ico a b, (w (φ n)).residueProfile q r t
  have hbound : ∀ n, |I n - J n| ≤ |a - left n| + |b - right n| := by
    intro n
    have hnorm : ∀ t : ℝ, ‖(w (φ n)).residueProfile q r t‖ ≤ 1 := fun t => by
      have ht := (w (φ n)).residueProfile_unit q r t
      simpa only [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
    have hIa : |∫ t in (left n)..a, (w (φ n)).residueProfile q r t| ≤ |a - left n| := by
      simpa only [Real.norm_eq_abs, one_mul] using
        intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hnorm t)
    have hIb : |∫ t in (right n)..b, (w (φ n)).residueProfile q r t| ≤ |b - right n| := by
      simpa only [Real.norm_eq_abs, one_mul] using
        intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hnorm t)
    dsimp [I, J]
    rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (horder n), ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_interval_sub_interval_comm
        ((w (φ n)).residueProfile_intervalIntegrable q r (left n) (right n))
        ((w (φ n)).residueProfile_intervalIntegrable q r a b)
        ((w (φ n)).residueProfile_intervalIntegrable q r (left n) a)]
    exact (abs_sub _ _).trans (add_le_add hIa hIb)
  have hzero : Tendsto (fun n => |a - left n| + |b - right n|) atTop (nhds 0) := by
    have ha := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (nhds a)).sub hleft).abs
    have hb := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => b) atTop (nhds b)).sub hright).abs
    simpa only [sub_self, abs_zero, add_zero] using ha.add hb
  have hdiff : Tendsto (fun n => I n - J n) atTop (nhds 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) hbound hzero
  have hlimJ : Tendsto J atTop (nhds mass) := hlim
  have heq : (fun n => J n + (I n - J n)) = I := by funext n; ring
  simpa only [heq, add_zero] using hlimJ.add hdiff

end Erdos197Density

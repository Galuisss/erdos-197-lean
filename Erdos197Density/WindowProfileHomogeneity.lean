import Erdos197Density.WindowTranslationLimits
import Erdos197Density.Homogeneity

/-! Local translation invariance of the residue-profile limits. -/

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

theorem NearFullWindows.residue_profile_translation_invariant {ratio : ℝ}
    (w : NearFullWindows ratio) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (q r : ℕ) (hq : 0 < q) (hr : r < q) (g : ℝ → ℝ)
    (hlim : ∀ s : Set ℝ, MeasurableSet s →
      Tendsto (fun n => ∫ t in s, (w (φ n)).residueProfile q r t
        ∂volume.restrict (Set.Icc 1 ratio)) atTop
        (nhds (∫ t in s, g t ∂volume.restrict (Set.Icc 1 ratio)))) :
    LocallyTranslationInvariantOn g 1 ratio := by
  intro A B D hD hA hAB hB
  have hA₀ : 1 ≤ A := by linarith
  have hB₀ : B ≤ ratio := by linarith
  have hA₁ : 1 ≤ A + D := by linarith
  have hB₁ : B + D ≤ ratio := by linarith
  have heq₀ : ∀ f : ℝ → ℝ,
      (∫ t in Set.Ico A B, f t ∂volume.restrict (Set.Icc 1 ratio)) =
        ∫ t in Set.Ico A B, f t := fun f => integral_restricted_window_Ico f hA₀ hB₀
  have heq₁ : ∀ f : ℝ → ℝ,
      (∫ t in Set.Ico (A + D) (B + D), f t ∂volume.restrict (Set.Icc 1 ratio)) =
        ∫ t in Set.Ico (A + D) (B + D), f t :=
    fun f => integral_restricted_window_Ico f hA₁ hB₁
  have hlim₀ : Tendsto (fun n => ∫ t in Set.Ico A B, (w (φ n)).residueProfile q r t)
      atTop (nhds (∫ t in Set.Ico A B, g t)) := by
    simpa only [heq₀] using hlim (Set.Ico A B) measurableSet_Ico
  have hlim₁ : Tendsto (fun n => ∫ t in Set.Ico (A + D) (B + D), (w (φ n)).residueProfile q r t)
      atTop (nhds (∫ t in Set.Ico (A + D) (B + D), g t)) := by
    simpa only [heq₁] using hlim (Set.Ico (A + D) (B + D)) measurableSet_Ico
  exact w.translation_profile_limit_eq hφ q r hq hr A B D _ _ hD hA hAB hB hlim₀ hlim₁

theorem NearFullWindows.exists_translation_invariant_residue_profiles {ratio : ℝ}
    (w : NearFullWindows ratio) :
    ∃ g : ℕ × ℕ → ℝ → ℝ, (∀ qr, Measurable (g qr)) ∧
      (∀ qr t, 0 ≤ g qr t ∧ g qr t ≤ 1) ∧
      (∀ q, 0 < q → ∀ r, r < q → LocallyTranslationInvariantOn (g (q, r)) 1 ratio) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ q, ∃ r, r < q + 1 ∧ ∀ᶠ n in atTop, (w (φ n)).anchor % (q + 1) = r) ∧
        ∀ (qr : ℕ × ℕ) (s : Set ℝ), MeasurableSet s →
          Tendsto (fun n => ∫ t in s, (w (φ n)).residueProfile qr.1 qr.2 t
            ∂volume.restrict (Set.Icc 1 ratio)) atTop
            (nhds (∫ t in s, g qr t ∂volume.restrict (Set.Icc 1 ratio))) := by
  obtain ⟨g, hg, hunit, φ, hφ, hstable, hlim⟩ := w.exists_stable_residue_profiles
  let f := fun qr t => max 0 (min 1 (g qr t))
  have hf : ∀ qr, Measurable (f qr) := fun qr => measurable_const.max (measurable_const.min (hg qr))
  have hfunit : ∀ qr t, 0 ≤ f qr t ∧ f qr t ≤ 1 := by
    intro qr t
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hfae : ∀ qr, ∀ᵐ t ∂volume.restrict (Set.Icc 1 ratio), f qr t = g qr t := by
    intro qr
    filter_upwards [hunit qr] with t ht
    simp only [f, min_eq_right ht.2, max_eq_right ht.1]
  have hflim : ∀ (qr : ℕ × ℕ) (s : Set ℝ), MeasurableSet s →
      Tendsto (fun n => ∫ t in s, (w (φ n)).residueProfile qr.1 qr.2 t
        ∂volume.restrict (Set.Icc 1 ratio)) atTop
        (nhds (∫ t in s, f qr t ∂volume.restrict (Set.Icc 1 ratio))) := by
    intro qr s hs
    have he : (∫ t in s, f qr t ∂volume.restrict (Set.Icc 1 ratio)) =
        ∫ t in s, g qr t ∂volume.restrict (Set.Icc 1 ratio) :=
      integral_congr_ae (ae_restrict_of_ae (hfae qr))
    rw [he]
    exact hlim qr s hs
  refine ⟨f, hf, hfunit, ?_, φ, hφ, hstable, hflim⟩
  intro q hq r hr
  exact w.residue_profile_translation_invariant hφ q r hq hr (f (q, r)) (hflim (q, r))

end Erdos197Density

import Erdos197Density.WindowProfileHomogeneity
import Erdos197Density.WindowMass
import Erdos197Density.LocalHomogeneity

/-! Constant residue densities in a nearly full window sequence. -/

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

def ConstantResidueProfileLimits {ratio : ℝ} (w : NearFullWindows ratio)
    (b : ∀ q : ℕ, Fin q → ℝ) (φ : ℕ → ℕ) : Prop :=
  ∀ (q : ℕ) (r : Fin q) (s : Set ℝ), MeasurableSet s →
    Tendsto (fun n => ∫ t in s, (w (φ n)).residueProfile q r t
      ∂volume.restrict (Set.Icc 1 ratio)) atTop
      (nhds ((volume.restrict (Set.Icc 1 ratio)).real s * b q r))

theorem ConstantResidueProfileLimits.interval {ratio : ℝ} {w : NearFullWindows ratio}
    {b : ∀ q : ℕ, Fin q → ℝ} {φ : ℕ → ℕ} (h : ConstantResidueProfileLimits w b φ)
    (q : ℕ) (r : Fin q) {A B : ℝ} (hA : 1 ≤ A) (hB : B ≤ ratio) (hAB : A ≤ B) :
    Tendsto (fun n => ∫ t in Set.Ico A B, (w (φ n)).residueProfile q r t)
      atTop (nhds ((B - A) * b q r)) := by
  have hsub : Set.Ico A B ⊆ Set.Icc 1 ratio := fun _ ht => ⟨hA.trans ht.1, ht.2.le.trans hB⟩
  have hvol : (volume.restrict (Set.Icc 1 ratio)).real (Set.Ico A B) = B - A := by
    rw [measureReal_restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr hsub,
      Real.volume_real_Ico_of_le hAB]
  have heq : ∀ f : ℝ → ℝ,
      (∫ t in Set.Ico A B, f t ∂volume.restrict (Set.Icc 1 ratio)) =
        ∫ t in Set.Ico A B, f t := fun f => integral_restricted_window_Ico f hA hB
  have hl := h q r (Set.Ico A B) measurableSet_Ico
  rw [hvol] at hl
  simpa only [heq] using hl

theorem NearFullWindows.exists_constant_residue_profiles {ratio : ℝ}
    (w : NearFullWindows ratio) (hratio : 2 < ratio) :
    ∃ b : ∀ q : ℕ, Fin q → ℝ, (∀ q r, b q r ∈ Set.Icc (0 : ℝ) 1) ∧
      b 1 0 = 1 / 2 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ q, ∃ r, r < q + 1 ∧ ∀ᶠ n in atTop, (w (φ n)).anchor % (q + 1) = r) ∧
        ∀ (q : ℕ) (r : Fin q) (s : Set ℝ), MeasurableSet s →
          Tendsto (fun n => ∫ t in s, (w (φ n)).residueProfile q r t
            ∂volume.restrict (Set.Icc 1 ratio)) atTop
            (nhds ((volume.restrict (Set.Icc 1 ratio)).real s * b q r)) := by
  obtain ⟨g, hg, hunit, hinv, φ, hφ, hstable, hlim⟩ := w.exists_translation_invariant_residue_profiles
  have hconst : ∀ q (r : Fin q), ConstantDensityOn (g (q, r)) 1 ratio := by
    intro q r
    have hq : 0 < q := by have := r.isLt; omega
    exact constantDensityOn_of_local_translation_invariance (hg (q, r)) (hunit (q, r))
      (by linarith) (hinv q hq r r.isLt)
  unfold ConstantDensityOn at hconst
  choose b hb hbae using hconst
  have hlimb : ∀ (q : ℕ) (r : Fin q) (s : Set ℝ), MeasurableSet s →
      Tendsto (fun n => ∫ t in s, (w (φ n)).residueProfile q r t
        ∂volume.restrict (Set.Icc 1 ratio)) atTop
        (nhds ((volume.restrict (Set.Icc 1 ratio)).real s * b q r)) := by
    intro q r s hs
    have he : (∫ t in s, g (q, r) t ∂volume.restrict (Set.Icc 1 ratio)) =
        (volume.restrict (Set.Icc 1 ratio)).real s * b q r := by
      calc
        _ = ∫ _ in s, b q r ∂volume.restrict (Set.Icc 1 ratio) :=
          integral_congr_ae (ae_restrict_of_ae (hbae q r))
        _ = _ := by simp only [integral_const, measureReal_restrict_apply MeasurableSet.univ,
            Set.univ_inter, smul_eq_mul]
    have hl := hlim (q, r) s hs
    rwa [he] at hl
  have hhalf : b 1 0 = 1 / 2 := by
    have htotal := hlimb 1 0 (Set.Ico 1 ratio) measurableSet_Ico
    have hsub : Set.Ico 1 ratio ⊆ Set.Icc 1 ratio := Set.Ico_subset_Icc_self
    have hvol : (volume.restrict (Set.Icc 1 ratio)).real (Set.Ico 1 ratio) = ratio - 1 := by
      rw [measureReal_restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr hsub,
        Real.volume_real_Ico_of_le (by linarith : 1 ≤ ratio)]
    rw [hvol] at htotal
    have heq : ∀ f : ℝ → ℝ,
        (∫ t in Set.Ico 1 ratio, f t ∂volume.restrict (Set.Icc 1 ratio)) =
          ∫ t in Set.Ico 1 ratio, f t := fun f => integral_restricted_window_Ico f le_rfl le_rfl
    have htotal' : Tendsto (fun n => ∫ t in Set.Ico 1 ratio, (w (φ n)).residueProfile 1 0 t)
        atTop (nhds ((ratio - 1) * b 1 0)) := by simpa only [heq, Fin.val_zero] using htotal
    have hh := w.half_profile_total_mass hφ (by linarith) ((ratio - 1) * b 1 0) htotal'
    apply mul_left_cancel₀ (show ratio - 1 ≠ 0 from by linarith)
    linarith only [hh]
  exact ⟨b, hb, hhalf, φ, hφ, hstable, hlimb⟩

end Erdos197Density

import Erdos197Density.WindowReflectionLimits
import Erdos197Density.WindowProductLimits

/-! Half-density limits in every fixed residue class. -/

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

def HalfResidueProfileLimits {ratio : ℝ} (w : NearFullWindows ratio) (φ : ℕ → ℕ) : Prop :=
  ∀ (q : ℕ) (r : Fin q) (s : Set ℝ), MeasurableSet s →
    Tendsto (fun n => ∫ t in s, (w (φ n)).residueProfile q r t
      ∂volume.restrict (Set.Icc 1 ratio)) atTop
      (nhds ((volume.restrict (Set.Icc 1 ratio)).real s / 2))

theorem NearFullWindows.exists_half_residue_profiles {ratio : ℝ}
    (w : NearFullWindows ratio) (hratio : 2 < ratio) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ HalfResidueProfileLimits w φ := by
  obtain ⟨b, _hb, hhalf, φ, hφ, hstable, hlim⟩ := w.exists_constant_residue_profiles hratio
  have h : ConstantResidueProfileLimits w b φ := hlim
  have hhalfAll : ∀ q (r : Fin q), b q r = 1 / 2 := by
    intro q r
    have : NeZero q := ⟨Nat.ne_of_gt r.pos⟩
    have hp : 0 < q * 2 := Nat.mul_pos r.pos (by omega)
    obtain ⟨a, ha, haStable⟩ := hstable (q * 2 - 1)
    have he : q * 2 - 1 + 1 = q * 2 := by omega
    rw [he] at ha haStable
    let anchor := (a : ZMod (q * 2))
    have hcastStable : ∀ᶠ n in atTop, ((w (φ n)).anchor : ZMod (q * 2)) = anchor := by
      filter_upwards [haStable] with n hn
      rw [← ZMod.natCast_mod (w (φ n)).anchor (q * 2), hn]
    exact h.half_of_stable_anchor hφ hratio hhalf q anchor hcastStable r
  refine ⟨φ, hφ, ?_⟩
  intro q r s hs
  simpa only [hhalfAll, mul_one_div, mul_one] using hlim q r s hs

theorem HalfResidueProfileLimits.product {ratio : ℝ} {w : NearFullWindows ratio}
    {φ : ℕ → ℕ} (h : HalfResidueProfileLimits w φ) (q : ℕ) (r : Fin q)
    (E : Set (ℝ × ℝ)) (hE : MeasurableSet E) :
    Tendsto (fun n => ∫ z in E,
      (w (φ n)).residueProfile q r z.1 * (w (φ n)).residueProfile q r z.2
      ∂(volume.restrict (Set.Icc 1 ratio)).prod (volume.restrict (Set.Icc 1 ratio))) atTop
      (nhds (((volume.restrict (Set.Icc 1 ratio)).prod (volume.restrict (Set.Icc 1 ratio))).real E / 4)) := by
  have hlim : ∀ s : Set ℝ, MeasurableSet s →
      Tendsto (fun n => ∫ t in s, (w (φ n)).residueProfile q r t
        ∂volume.restrict (Set.Icc 1 ratio)) atTop
        (nhds ((1 / 2 : ℝ) * (volume.restrict (Set.Icc 1 ratio)).real s)) := by
    intro s hs
    simpa only [div_eq_mul_inv, one_div, one_mul, mul_comm] using h q r s hs
  have hh := bounded_product_profile_limit
    (fun n => (w (φ n)).residueProfile q r) (fun n => (w (φ n)).residueProfile q r)
    (fun n => (w (φ n)).residueProfile_measurable q r)
    (fun n => (w (φ n)).residueProfile_measurable q r)
    (fun n t => (w (φ n)).residueProfile_unit q r t)
    (fun n t => (w (φ n)).residueProfile_unit q r t) (1 / 2) (1 / 2) hlim hlim E hE
  norm_num only [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at hh
  simpa only [one_div_mul_eq_div] using hh

end Erdos197Density

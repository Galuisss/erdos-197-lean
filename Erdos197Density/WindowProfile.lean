import Erdos197Density.Window
import Erdos197Density.SimultaneousCompactness

/-! Half-prefix indicators and their common residue-profile limits. -/

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

noncomputable section
open Classical

theorem NearFullWindows.scale_tendsto {ratio : ℝ} (w : NearFullWindows ratio) :
    Tendsto (fun i => (w i).scale) atTop atTop :=
  tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (w i).scale_lower) tendsto_id

theorem NearFullWindows.anchor_ratio_tendsto {ratio : ℝ} (w : NearFullWindows ratio) :
    Tendsto (fun i => ((w i).anchor : ℝ) / (w i).scale) atTop (nhds 0) := by
  have hd : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun i => by linarith) tendsto_natCast_atTop_atTop
  apply squeeze_zero (fun _ => by positivity) _ (hd.const_div_atTop 1)
  intro i
  have hN : (0 : ℝ) < (w i).scale := by
    exact_mod_cast (show 0 < (w i).scale from by have := (w i).scale_lower; omega)
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hm : ((w i).anchor : ℝ) * ((i : ℝ) + 1) ≤ (w i).scale := by
    have hm := (Nat.mul_le_mul_left (i + 1) (Nat.le_succ (w i).anchor)).trans (w i).anchor_size
    have hm' : (w i).anchor * (i + 1) ≤ (w i).scale := by simpa [mul_comm] using hm
    exact_mod_cast hm'
  apply (div_le_iff₀ hN).mpr
  calc
    ((w i).anchor : ℝ) ≤ (w i).scale / ((i : ℝ) + 1) := (le_div_iff₀ hi).mpr hm
    _ = (1 / ((i : ℝ) + 1)) * (w i).scale := by ring

theorem NearFullWindows.missing_ratio_tendsto {ratio : ℝ} (w : NearFullWindows ratio) :
    Tendsto (fun i => (missingCount (w i).points (w i).scale ⌊ratio * (w i).scale⌋₊ : ℝ) /
      (w i).scale) atTop (nhds 0) := by
  have hd : Tendsto (fun i : ℕ => (i : ℝ) + 4) atTop atTop :=
    tendsto_atTop_mono (fun i => by linarith) tendsto_natCast_atTop_atTop
  apply squeeze_zero (fun _ => by positivity) _ (hd.const_div_atTop 1)
  intro i
  have hN : (0 : ℝ) < (w i).scale := by
    exact_mod_cast (show 0 < (w i).scale from by have := (w i).scale_lower; omega)
  apply (div_le_iff₀ hN).mpr
  exact (w i).missing_bound.le.trans_eq (by ring)

def AnchoredWindow.entries {ratio : ℝ} {i : ℕ} (w : AnchoredWindow ratio i) : Finset ℕ :=
  (Finset.Icc w.scale ⌊ratio * w.scale⌋₊).filter (· ∈ w.points)

theorem AnchoredWindow.entries_subset {ratio : ℝ} {i : ℕ} (w : AnchoredWindow ratio i) :
    (w.entries : Set ℕ) ⊆ w.points := fun _ hn => (Finset.mem_filter.mp hn).2

def AnchoredWindow.halfCut {ratio : ℝ} {i : ℕ} (w : AnchoredWindow ratio i) : ℕ :=
  Classical.choose (w.admissible.exists_prefix_card w.entries w.entries_subset
    (w.entries.card / 2) (Nat.div_le_self _ _))

theorem AnchoredWindow.halfCut_spec {ratio : ℝ} {i : ℕ} (w : AnchoredWindow ratio i) :
    (w.entries.filter (fun x => w.rank x < w.halfCut)).card = w.entries.card / 2 :=
  Classical.choose_spec (w.admissible.exists_prefix_card w.entries w.entries_subset
    (w.entries.card / 2) (Nat.div_le_self _ _))

def AnchoredWindow.mark {ratio : ℝ} {i : ℕ} (w : AnchoredWindow ratio i) (n : ℕ) : ℝ :=
  if n ∈ w.entries ∧ w.rank n < w.halfCut then 1 else 0

def AnchoredWindow.residueProfile {ratio : ℝ} {i : ℕ} (w : AnchoredWindow ratio i)
    (q r : ℕ) (t : ℝ) : ℝ :=
  w.mark (q * ⌊(w.scale : ℝ) * t / q⌋₊ + r)

theorem AnchoredWindow.mark_unit {ratio : ℝ} {i : ℕ} (w : AnchoredWindow ratio i) (n : ℕ) :
    0 ≤ w.mark n ∧ w.mark n ≤ 1 := by
  unfold mark
  split_ifs <;> norm_num

theorem AnchoredWindow.residueProfile_measurable {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) (q r : ℕ) : Measurable (w.residueProfile q r) := by
  have hf : Measurable (fun t : ℝ => (w.scale : ℝ) * t / q) :=
    (measurable_id.const_mul _).div_const _
  exact (measurable_of_countable (fun n : ℕ => w.mark (q * n + r))).comp hf.nat_floor

theorem AnchoredWindow.residueProfile_unit {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) (q r : ℕ) (t : ℝ) :
    0 ≤ w.residueProfile q r t ∧ w.residueProfile q r t ≤ 1 := w.mark_unit _

/-- All residue profiles have measurable dominated limits along one subsequence. -/
theorem NearFullWindows.exists_residue_profiles {ratio : ℝ} (w : NearFullWindows ratio) :
    ∃ g : ℕ × ℕ → ℝ → ℝ, (∀ qr, Measurable (g qr)) ∧
      (∀ qr, ∀ᵐ t ∂volume.restrict (Set.Icc 1 ratio), 0 ≤ g qr t ∧ g qr t ≤ 1) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ (qr : ℕ × ℕ) (s : Set ℝ), MeasurableSet s →
          Tendsto (fun n => ∫ t in s, (w (φ n)).residueProfile qr.1 qr.2 t
            ∂volume.restrict (Set.Icc 1 ratio)) atTop
            (nhds (∫ t in s, g qr t ∂volume.restrict (Set.Icc 1 ratio))) := by
  apply exists_simultaneous_bounded_profile_subsequence
    (fun (qr : ℕ × ℕ) n => (w n).residueProfile qr.1 qr.2)
  · intro qr n
    exact (w n).residueProfile_measurable qr.1 qr.2
  · intro qr n
    exact Eventually.of_forall (fun t => (w n).residueProfile_unit qr.1 qr.2 t)

end
end Erdos197Density

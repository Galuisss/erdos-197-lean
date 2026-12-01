import Erdos197Density.AlphaCompanionBudgets
import Erdos197Density.ExtremalAnchors
import Erdos197Density.InitialResidueLimits
import Erdos197Density.ResidueRefinement

namespace Erdos197Density

open Filter
open scoped Topology
noncomputable section

/-- Anchored extremal initial segments carry uniform absolute companion-hole budgets. -/
theorem exists_anchored_alpha_extremal_data {q : ℕ} (hq : 0 < q)
    (hwindows : ExplicitWindowStatement) (hAlpha : 39 / 41 ≤ alpha)
    (P : ℕ → Set ℕ → ℕ → Prop)
    (hP : ∀ i S, Permutable S → ∀ᶠ X in atTop, P i S X) :
    ∃ (S : ℕ → Set ℕ) (X B : ℕ → ℕ) (rank : ℕ → ℕ → ℕ)
      (anchor : ℕ → Fin (12 * q) → ℕ),
      (∀ i, Permutable (S i)) ∧ (∀ i, Admissible (S i) (rank i)) ∧
      (∀ i, i + 1 ≤ B i) ∧ (∀ i, P i (S i) (X i)) ∧ Tendsto X atTop atTop ∧
      Tendsto (fun i => densityRatio (S i) (X i)) atTop (nhds alpha) ∧
      (∀ r : Fin (12 * q), Tendsto (fun i => residueDensityRatio (S i) (X i) (12 * q) r)
        atTop (nhds alpha)) ∧
      Tendsto (fun i => (B i : ℝ) / X i) atTop (nhds 0) ∧
      (∀ᶠ i in atTop, ∀ r : Fin (12 * q),
        anchor i r ∈ S i ∧ anchor i r % (12 * q) = r.val ∧ anchor i r < B i ∧
          ∀ y, B i ≤ y → y ∈ S i → rank i (anchor i r) < rank i y) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
        (∀ r : Fin q,
          (q : ℝ) * (intervalResidueCount (S i)ᶜ 1 (X i / 3) q r : ℝ) / X i ≤
            (1 - alpha) - 1 / 99 + η) ∧
        (∀ r : Fin q,
          (q : ℝ) * (intervalResidueCount (S i)ᶜ (X i / 6) (X i / 4) q r : ℝ) / X i ≤
            5 * (1 - alpha) / 6 - 3 / 172 + η) ∧
        ∀ r : Fin (2 * q),
          ((2 * q : ℕ) : ℝ) * (intervalResidueCount (S i)ᶜ (X i / 3) (X i / 2) (2 * q) r : ℝ) / X i ≤
            2 * (1 - alpha) / 3 + η := by
  let e := fun i : ℕ => (1 : ℝ) / (i + 1)
  let Q := fun i (S : Set ℕ) X => P i S X ∧
    (∀ r : Fin q,
      (q : ℝ) * (intervalResidueCount Sᶜ 1 (X / 3) q r : ℝ) / X ≤
        (q : ℝ) * (intervalResidueCount Sᶜ 1 X q r : ℝ) / X - 1 / 99 + e i) ∧
    (∀ r : Fin q,
      (q : ℝ) * (intervalResidueCount Sᶜ (X / 6) (X / 4) q r : ℝ) / X ≤
        (q : ℝ) * (intervalResidueCount Sᶜ 1 X q r : ℝ) / X -
          (1 - alpha) / 6 - 3 / 172 + e i) ∧
    ∀ r : Fin (2 * q),
      ((2 * q : ℕ) : ℝ) * (intervalResidueCount Sᶜ (X / 3) (X / 2) (2 * q) r : ℝ) / X ≤
        ((2 * q : ℕ) : ℝ) * (intervalResidueCount Sᶜ 1 X (2 * q) r : ℝ) / X -
          (1 - alpha) / 3 + e i
  have he : ∀ i, 0 < e i := by intro i; dsimp only [e]; positivity
  have hQ : ∀ i S, Permutable S → ∀ᶠ X in atTop, Q i S X := by
    intro i S hS
    have h₁ := eventually_all.mpr (fun r : Fin q =>
      hS.eventually_third_initial_holeMass_le hwindows hq r.isLt (he i))
    have h₂ := eventually_all.mpr (fun r : Fin q =>
      hS.eventually_sixth_fourth_holeMass_le hwindows hq r.isLt (he i))
    have h₃ := eventually_all.mpr (fun r : Fin (2 * q) =>
      hS.eventually_third_half_holeMass_le (by omega : 0 < 2 * q) r.isLt (he i))
    exact (hP i S hS).and (h₁.and (h₂.and h₃))
  obtain ⟨S, X, B, rank, anchor, hS, hrank, hB, hQi, hX, hwhole, hclasses, hBX, hanchor⟩ :=
    exists_anchored_extremal_initials (12 * q) (by omega) (by linarith) Q hQ
  have hclassesq := initial_residue_limits_of_dvd hq (by omega : 0 < 12 * q)
    (show q ∣ 12 * q from ⟨12, by ring⟩) hclasses
  have hclasses₂q := initial_residue_limits_of_dvd (by omega : 0 < 2 * q) (by omega : 0 < 12 * q)
    (show 2 * q ∣ 12 * q from ⟨6, by ring⟩) hclasses
  have hholesq := fun r : Fin q => initial_residue_holeMass_tendsto hX hq r.isLt (hclassesq r)
  have hholes₂q := fun r : Fin (2 * q) =>
    initial_residue_holeMass_tendsto hX (by omega : 0 < 2 * q) r.isLt (hclasses₂q r)
  have heps : Tendsto e atTop (nhds 0) := by
    have ht : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun i => by linarith) tendsto_natCast_atTop_atTop
    exact ht.const_div_atTop 1
  refine ⟨S, X, B, rank, anchor, hS, hrank, hB, (fun i => (hQi i).1),
    hX, hwhole, hclasses, hBX, hanchor, ?_⟩
  intro η hη
  have hevent := (tendsto_order.mp heps).2 (η / 2) (by linarith)
  have hqevent := eventually_all.mpr (fun r : Fin q =>
    (tendsto_order.mp (hholesq r)).2 ((1 - alpha) + η / 2) (by linarith))
  have h₂qevent := eventually_all.mpr (fun r : Fin (2 * q) =>
    (tendsto_order.mp (hholes₂q r)).2 ((1 - alpha) + η / 2) (by linarith))
  filter_upwards [hevent, hqevent, h₂qevent] with i hei hqi h₂qi
  refine ⟨?_, ?_, ?_⟩
  · intro r
    have hh := (hQi i).2.1 r
    linarith only [hh, hqi r, hei]
  · intro r
    have hh := (hQi i).2.2.1 r
    linarith only [hh, hqi r, hei]
  · intro r
    have hh := (hQi i).2.2.2 r
    linarith only [hh, h₂qi r, hei]

end
end Erdos197Density

import Erdos197Density.HeightUpper
import Erdos197Density.NominalIntervals

namespace Erdos197Density.PhaseEvolution

theorem rightEndpoint_unique (F : PhaseEvolution) {k : ℕ} {u b c : ℚ}
    (hb : F.rightEndpoint k u b) (hc : F.rightEndpoint k u c) : b = c :=
  le_antisymm (hb.2.2 c hc.1 hc.2.1) (hc.2.2 b hb.1 hb.2.1)

end Erdos197Density.PhaseEvolution

namespace Erdos197Density.PhaseGrid

theorem eventually_no_other_physicalBoundary : ∃ D₀ : ℕ, ∀ D Q : ℝ,
    evolution.physicalBoundary D → evolution.physicalBoundary Q → (D₀ : ℝ) ≤ D →
      |Q - D| ≤ 9 * boundaryWidth D → Q = D := by
  obtain ⟨D₀, hD₀⟩ := eventually_no_other_boundary
  refine ⟨D₀, ?_⟩
  intro D Q hD hQ hlarge hdist
  obtain ⟨k, a, ha, hDa⟩ := hD
  obtain ⟨l, d, hd, hQd⟩ := hQ
  have hDcenter : D = (PhaseEvolution.boundaryCenter k a : ℝ) := by
    simpa [PhaseEvolution.boundaryCenter] using hDa
  have hQcenter : Q = (PhaseEvolution.boundaryCenter l d : ℝ) := by
    simpa [PhaseEvolution.boundaryCenter] using hQd
  have hlarge' : (D₀ : ℝ) ≤ (PhaseEvolution.boundaryCenter k a : ℝ) := by
    simpa only [hDcenter] using hlarge
  have hdist' : |(PhaseEvolution.boundaryCenter l d : ℝ) - PhaseEvolution.boundaryCenter k a| ≤
      9 * boundaryWidth (PhaseEvolution.boundaryCenter k a) := by
    simpa only [hDcenter, hQcenter] using hdist
  have heq := hD₀ k l a d ha hd hlarge' hdist'
  have heqR : (PhaseEvolution.boundaryCenter l d : ℝ) = PhaseEvolution.boundaryCenter k a := by
    exact_mod_cast heq
  simpa only [hDcenter, hQcenter] using heqR

/-- Height transfers avoid the neighbourhood of any boundary of the opposite right-hand color. -/
theorem eventually_height_boundary_free : ∃ D₀ : ℕ, ∀ s n : ℕ, ∀ color : PrincipalColor,
    stageOperation s = some (.increaseHeight color) → n ∈ evolution.heightPointsAt s →
      ∀ D : ℝ, evolution.physicalBoundary D → (D₀ : ℝ) ≤ D →
        evolution.nominalColorReal D ≠ color →
          |(n : ℝ) - D| ≤ 9 * boundaryWidth D → False := by
  obtain ⟨D₀, hD₀⟩ := eventually_no_other_physicalBoundary
  refine ⟨D₀, ?_⟩
  intro s n color hs hn D hD hlarge hcolor hdist
  have hsprop := height_stage_properties hs
  have hnominal := evolution.heightPointsAt_nominal_color hs hn
  obtain ⟨hG, c, hc, hstage, hstage', hnominal', haddress, b, hb, hkeep⟩ := hn
  have hnpos : 1 ≤ n := by
    by_contra h
    have hz : n = 0 := by omega
    simp [hz, PhaseEvolution.layer, layerStage_zero] at hstage
    omega
  have hdiff : evolution.nominalColor n ≠ evolution.nominalColorReal D := by
    intro heq
    exact hcolor (heq.symm.trans hnominal)
  have hunique : ∀ Q : ℝ, evolution.physicalBoundary Q → min (n : ℝ) D < Q →
      Q ≤ max (n : ℝ) D → Q = D := by
    intro Q hQ hlo hhi
    have hdistQ : |Q - D| ≤ 9 * boundaryWidth D := by
      rcases le_total (n : ℝ) D with hnd | hdn
      · simp only [min_eq_left hnd, max_eq_right hnd] at hlo hhi
        have hbounds := abs_le.mp hdist
        apply abs_le.mpr
        constructor <;> linarith
      · simp only [min_eq_right hdn, max_eq_left hdn] at hlo hhi
        have hbounds := abs_le.mp hdist
        apply abs_le.mpr
        constructor <;> linarith
    exact hD₀ D Q hD hQ hlarge hdistQ
  obtain ⟨hleft, b', hb', hDb⟩ := evolution.rightEndpoint_of_nominalColor_ne_boundary
    evolution_one_mem evolution_phase_bounds hnpos hD hdiff hunique
  have hbb := evolution.rightEndpoint_unique hb hb'
  rw [← hbb] at hDb
  have hkeep' : (n : ℝ) < D - 10 * boundaryWidth D := by simpa only [← hDb] using hkeep
  have hwpos := boundaryWidth_pos (evolution.physicalBoundary_ge_one evolution_phase_bounds hD)
  have hbounds := abs_le.mp hdist
  linarith

end Erdos197Density.PhaseGrid

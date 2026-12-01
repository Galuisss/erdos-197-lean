import Erdos197Density.Selection

namespace Erdos197Density

theorem stageExponent_le_iff_le_layerStage (s k : ℕ) : stageExponent s ≤ k ↔ s ≤ layerStage k := by
  constructor
  · intro h
    by_contra hidx
    have hidx' : layerStage k + 1 ≤ s := by omega
    have hbound := stageExponent_strictMono.monotone hidx'
    have := layerStage_upper k
    omega
  · intro h
    exact (stageExponent_strictMono.monotone h).trans (layerStage_lower k)

theorem layerStage_monotone : Monotone layerStage := by
  intro k l hkl
  apply (stageExponent_le_iff_le_layerStage _ _).mp
  exact (layerStage_lower k).trans hkl

theorem change_stage_iff (s : ℕ) : stageOperation s = some .changeSelections ↔ s % 60 = 40 := by
  unfold stageOperation
  split_ifs <;> simp_all

theorem split_stage_iff (s : ℕ) : stageOperation s = some .split ↔ s % 60 = 20 := by
  unfold stageOperation
  split_ifs <;> simp_all

theorem height_stage_properties {s : ℕ} {color : PrincipalColor}
    (hs : stageOperation s = some (.increaseHeight color)) : 60 ≤ s ∧ s % 60 = 0 := by
  cases color <;> unfold stageOperation at hs <;> split_ifs at hs <;> simp_all <;> omega

namespace PhaseGrid

theorem evolution_phases_eq_of_no_split {k l : ℕ} (hkl : k ≤ l)
    (hnosplit : ∀ j : ℕ, k ≤ j → j < l → ¬ splitAtLayer j) : evolution.phases l = evolution.phases k := by
  classical
  revert hnosplit
  induction l, hkl using Nat.le_induction with
  | base => intro _; rfl
  | succ l hkl ih =>
    intro hno
    rw [evolution_phases_succ, ite_eq_right (hno l hkl (by omega))]
    apply ih
    intro j hkj hjl
    exact hno j hkj (by omega)

theorem evolution_phases_near_height {s : ℕ} {color : PrincipalColor}
    (hs : stageOperation s = some (.increaseHeight color)) {k : ℕ}
    (hlo : s - 20 ≤ layerStage k) (hhi : layerStage k ≤ s + 19) :
    evolution.phases k = evolution.phases (stageExponent (s - 20)) := by
  have hsprop := height_stage_properties hs
  have hklo := (stageExponent_le_iff_le_layerStage _ _).mpr hlo
  apply evolution_phases_eq_of_no_split hklo
  intro j hjlow hjhigh hsplit
  have hjstageLow := (stageExponent_le_iff_le_layerStage _ _).mp hjlow
  have hjstageHigh := (layerStage_monotone hjhigh.le).trans hhi
  have hsplitmod := (split_stage_iff _).mp hsplit.1
  omega

theorem lastSelectionChange_near_height {s : ℕ} {color : PrincipalColor}
    (hs : stageOperation s = some (.increaseHeight color)) {k : ℕ}
    (hlo : s - 20 ≤ layerStage k) (hhi : layerStage k ≤ s + 19) :
    PhaseEvolution.lastSelectionChange k = s - 20 := by
  classical
  have hsprop := height_stage_properties hs
  unfold PhaseEvolution.lastSelectionChange
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨hlo, ?_, ?_⟩
  · intro _
    apply (change_stage_iff _).mpr
    omega
  · intro j hlow hhigh hj
    have hjmod := (change_stage_iff j).mp hj
    omega

/-- On both sides of a height increase the selected boundaries are the designated left endpoints. -/
theorem evolution_selected_near_height {s : ℕ} {color : PrincipalColor}
    (hs : stageOperation s = some (.increaseHeight color)) {k : ℕ}
    (hlo : s - 19 ≤ layerStage k) (hhi : layerStage k ≤ s + 19)
    {a : ℚ} (ha : a ∈ evolution.phases k) :
    evolution.selectedBoundary k a ↔ evolution.nominalAt k a = color := by
  classical
  have hsprop := height_stage_properties hs
  have hidx : s - 20 ≤ layerStage k := by omega
  have hlast := lastSelectionChange_near_height hs hidx hhi
  have hgrid := evolution_phases_near_height hs hidx hhi
  have haold : a ∈ evolution.phases (stageExponent (s - 20)) := by simpa only [hgrid] using ha
  have hbirth := evolution.rayBirth_le haold
  have hchange : stageOperation (s - 20) = some .changeSelections := (change_stage_iff _).mpr (by omega)
  have hnext : PhaseEvolution.nextHeightColor (s - 20) = color := by
    unfold PhaseEvolution.nextHeightColor
    rw [show s - 20 + 20 = s by omega, hs]
  have hgap : stageExponent (s - 20) + 2 ≤ stageExponent (s - 20 + 1) := by
    rw [stageExponent]
    have := stageLength_ge (s - 20)
    omega
  have hstageLow : s - 20 + 1 ≤ layerStage k := by omega
  have hklow := (stageExponent_le_iff_le_layerStage _ _).mpr hstageLow
  have hkearly : ¬ k ≤ stageExponent (s - 20) + 1 := by omega
  simp [PhaseEvolution.selectedBoundary, hlast, hchange, hbirth, hkearly, hnext, ha]

end PhaseGrid
end Erdos197Density

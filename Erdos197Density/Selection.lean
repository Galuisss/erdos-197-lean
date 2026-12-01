import Erdos197Density.RayParity
import Erdos197Density.HeightGrowth
import Erdos197Density.ExceptionalBasic
import Erdos197Density.NearAP

namespace Erdos197Density

theorem layerStage_eq_of_bounds {k s : ℕ}
    (hlo : stageExponent s ≤ k) (hhi : k < stageExponent (s + 1)) : layerStage k = s := by
  have hle : layerStage k ≤ s := Nat.sInf_le hhi
  apply le_antisymm hle
  by_contra h
  have hidx : layerStage k + 1 ≤ s := by omega
  have hbound := stageExponent_strictMono.monotone hidx
  have := layerStage_upper k
  omega

theorem layerStage_succ (k : ℕ) : layerStage (k + 1) = layerStage k ∨
    (layerStage (k + 1) = layerStage k + 1 ∧
      k + 1 = stageExponent (layerStage (k + 1))) := by
  have hlo := layerStage_lower k
  have hhi := layerStage_upper k
  by_cases hnext : k + 1 < stageExponent (layerStage k + 1)
  · exact Or.inl (layerStage_eq_of_bounds (by omega) hnext)
  · have heq : k + 1 = stageExponent (layerStage k + 1) := by omega
    have hbound := stageExponent_strictMono (Nat.lt_succ_self (layerStage k + 1))
    change stageExponent (layerStage k + 1) < stageExponent (layerStage k + 1 + 1) at hbound
    have hs : layerStage (k + 1) = layerStage k + 1 :=
      layerStage_eq_of_bounds (by omega) (by omega)
    exact Or.inr ⟨hs, by simpa only [hs] using heq⟩

namespace PhaseEvolution

theorem rayBirth_le (F : PhaseEvolution) {k : ℕ} {a : ℚ} (ha : a ∈ F.phases k) : F.rayBirth a ≤ k :=
  Nat.sInf_le ha

theorem lastSelectionChange_exponent_le (k : ℕ) : stageExponent (lastSelectionChange k) ≤ k :=
  (stageExponent_strictMono.monotone (Nat.findGreatest_le (layerStage k))).trans (layerStage_lower k)

private theorem selected_pair_same_change (F : PhaseEvolution) {k : ℕ} {a : ℚ}
    (hnominal : F.nominalAt (k + 1) a ≠ F.nominalAt k a)
    (hsame : lastSelectionChange (k + 1) = lastSelectionChange k)
    (hselected : F.selectedBoundary k a) (hselected' : F.selectedBoundary (k + 1) a) :
    stageOperation (lastSelectionChange k) = some .changeSelections ∧
      k ≤ stageExponent (lastSelectionChange k) + 1 := by
  have hbirth := F.rayBirth_le hselected.1
  have h₀ := hselected.2
  have h₁ := hselected'.2
  change (if stageOperation (lastSelectionChange k) = some .changeSelections ∧
      F.rayBirth a ≤ stageExponent (lastSelectionChange k) then
    k ≤ stageExponent (lastSelectionChange k) + 1 ∨ F.nominalAt k a = nextHeightColor (lastSelectionChange k)
    else if F.rayBirth a = 0 then k % 2 = 0 else (k - F.rayBirth a) % 2 = 1) at h₀
  change (if stageOperation (lastSelectionChange (k + 1)) = some .changeSelections ∧
      F.rayBirth a ≤ stageExponent (lastSelectionChange (k + 1)) then
    k + 1 ≤ stageExponent (lastSelectionChange (k + 1)) + 1 ∨
      F.nominalAt (k + 1) a = nextHeightColor (lastSelectionChange (k + 1))
    else if F.rayBirth a = 0 then (k + 1) % 2 = 0 else (k + 1 - F.rayBirth a) % 2 = 1) at h₁
  rw [hsame] at h₁
  by_cases hactive : stageOperation (lastSelectionChange k) = some .changeSelections ∧
      F.rayBirth a ≤ stageExponent (lastSelectionChange k)
  · simp only [ite_eq_left hactive] at h₀ h₁
    refine ⟨hactive.1, ?_⟩
    by_contra h
    have hcolor := h₀.resolve_left (by omega)
    have hcolor' := h₁.resolve_left (by omega)
    exact hnominal (hcolor'.trans hcolor.symm)
  · simp only [ite_eq_right hactive] at h₀ h₁
    by_cases hz : F.rayBirth a = 0
    · simp only [ite_eq_left hz] at h₀ h₁
      omega
    · simp only [ite_eq_right hz] at h₀ h₁
      omega

end PhaseEvolution

namespace PhaseGrid

/-- Every double selection belongs to one of the designated change groups. -/
theorem evolution_selected_double_group {k : ℕ} {a : ℚ}
    (hselected : evolution.selectedBoundary k a)
    (hselected' : evolution.selectedBoundary (k + 1) a) :
    ∃ s : ℕ, stageOperation s = some .changeSelections ∧
      PhaseEvolution.inChangeRange s k ∧ PhaseEvolution.inChangeRange s (k + 1) := by
  classical
  by_cases hsame : PhaseEvolution.lastSelectionChange (k + 1) = PhaseEvolution.lastSelectionChange k
  · obtain ⟨hs, hupper⟩ := evolution.selected_pair_same_change
      (evolution_nominalAt_succ_ne k hselected.1) hsame hselected hselected'
    have hlower := PhaseEvolution.lastSelectionChange_exponent_le k
    refine ⟨PhaseEvolution.lastSelectionChange k, hs, ?_, ?_⟩ <;>
      unfold PhaseEvolution.inChangeRange <;> omega
  · rcases layerStage_succ k with hstage | ⟨hstage, htime⟩
    · have heq : PhaseEvolution.lastSelectionChange (k + 1) = PhaseEvolution.lastSelectionChange k := by
        unfold PhaseEvolution.lastSelectionChange
        rw [hstage]
      exact (hsame heq).elim
    · have hlast : PhaseEvolution.lastSelectionChange (k + 1) =
          if stageOperation (layerStage k + 1) = some .changeSelections then layerStage k + 1
          else PhaseEvolution.lastSelectionChange k := by
        unfold PhaseEvolution.lastSelectionChange
        rw [hstage, Nat.findGreatest_succ]
      have hs : stageOperation (layerStage k + 1) = some .changeSelections := by
        by_contra h
        rw [ite_eq_right h] at hlast
        exact hsame hlast
      refine ⟨layerStage k + 1, hs, ?_, ?_⟩ <;>
        unfold PhaseEvolution.inChangeRange <;> rw [hstage] at htime <;> omega

theorem doubled_boundary_representation {k l : ℕ} {a c : ℚ}
    (ha : a ∈ evolution.phases k) (hc : c ∈ evolution.phases l)
    (hdouble : PhaseEvolution.boundaryCenter l c = 2 * PhaseEvolution.boundaryCenter k a) :
    l = k + 1 ∧ c = a := by
  have heq : c * (2 : ℚ) ^ l = a * (2 : ℚ) ^ (k + 1) := by
    simpa only [PhaseEvolution.boundaryCenter, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hdouble
  have hlk := phase_exponent_le_of_le (evolution_phase_bounds l c hc).1
    (evolution_phase_bounds k a ha).2 heq.le
  have hkl := phase_exponent_le_of_le (evolution_phase_bounds k a ha).1
    (evolution_phase_bounds l c hc).2 heq.ge
  have hl : l = k + 1 := le_antisymm hlk hkl
  refine ⟨hl, ?_⟩
  rw [hl] at heq
  exact mul_right_cancel₀ (by positivity : (2 : ℚ) ^ (k + 1) ≠ 0) heq

theorem boundary_representation_eq {k l : ℕ} {a c : ℚ}
    (ha : a ∈ evolution.phases k) (hc : c ∈ evolution.phases l)
    (heq : PhaseEvolution.boundaryCenter k a = PhaseEvolution.boundaryCenter l c) : k = l ∧ a = c := by
  have heq' : a * (2 : ℚ) ^ k = c * (2 : ℚ) ^ l := by
    simpa only [PhaseEvolution.boundaryCenter, mul_comm] using heq
  have hkl := phase_exponent_le_of_le (evolution_phase_bounds k a ha).1
    (evolution_phase_bounds l c hc).2 heq'.le
  have hlk := phase_exponent_le_of_le (evolution_phase_bounds l c hc).1
    (evolution_phase_bounds k a ha).2 heq'.ge
  have hidx : k = l := le_antisymm hkl hlk
  refine ⟨hidx, ?_⟩
  rw [hidx] at heq'
  exact mul_right_cancel₀ (by positivity : (2 : ℚ) ^ l ≠ 0) heq'

theorem doubled_selected_boundaries_change_range {k l : ℕ} {a c : ℚ}
    (ha : evolution.selectedBoundary k a) (hc : evolution.selectedBoundary l c)
    (hdouble : PhaseEvolution.boundaryCenter l c = 2 * PhaseEvolution.boundaryCenter k a) :
    ∃ s : ℕ, stageOperation s = some .changeSelections ∧
      PhaseEvolution.inChangeRange s k ∧ PhaseEvolution.inChangeRange s l := by
  obtain ⟨hl, hca⟩ := doubled_boundary_representation ha.1 hc.1 hdouble
  subst l c
  exact evolution_selected_double_group ha hc

/-- Boundary points at doubled selected centres lie in one actual change support. -/
theorem doubled_boundary_points_same_change {k l y z : ℕ} {a c : ℚ}
    (hy : y ∈ evolution.boundaryInterval k a) (hz : z ∈ evolution.boundaryInterval l c)
    (hdouble : PhaseEvolution.boundaryCenter l c = 2 * PhaseEvolution.boundaryCenter k a) :
    ∃ s : ℕ, stageOperation s = some .changeSelections ∧
      y ∈ evolution.rawGroupSupport (.change s) ∧ z ∈ evolution.rawGroupSupport (.change s) := by
  obtain ⟨hl, hc⟩ := doubled_boundary_representation hy.1.1 hz.1.1 hdouble
  subst l c
  obtain ⟨s, hs, hyRange, hzRange⟩ := evolution_selected_double_group hy.1 hz.1
  refine ⟨s, hs, ?_, ?_⟩
  · simp only [PhaseEvolution.rawGroupSupport, ite_eq_left hs, Set.mem_ofPred_eq]
    exact ⟨k, a, hyRange, hy⟩
  · simp only [PhaseEvolution.rawGroupSupport, ite_eq_left hs, Set.mem_ofPred_eq]
    exact ⟨k + 1, a, hzRange, hz⟩

theorem evolution_split_birth_unselected (k : ℕ) (hsplit : splitAtLayer k) :
    ¬ evolution.selectedBoundary (k + 1) (splitCuts (completedSplits k)).1 ∧
      ¬ evolution.selectedBoundary (k + 1) (splitCuts (completedSplits k)).2 := by
  have hlow := layerStage_lower k
  have hhalf := hsplit.2
  have hlength := stageLength_ge (layerStage k)
  have hupper : k + 1 < stageExponent (layerStage k + 1) := by
    rw [stageExponent]
    omega
  have hstage : layerStage (k + 1) = layerStage k := layerStage_eq_of_bounds (by omega) hupper
  have hchange : stageExponent (PhaseEvolution.lastSelectionChange (k + 1)) ≤ k := by
    have hindex : PhaseEvolution.lastSelectionChange (k + 1) ≤ layerStage (k + 1) :=
      Nat.findGreatest_le (P := fun s => stageOperation s = some .changeSelections) (layerStage (k + 1))
    rw [hstage] at hindex
    exact (stageExponent_strictMono.monotone hindex).trans hlow
  have hnew : ∀ a : ℚ, evolution.rayBirth a = k + 1 → ¬ evolution.selectedBoundary (k + 1) a := by
    intro a hbirth
    have hnot : ¬ k + 1 ≤ stageExponent (PhaseEvolution.lastSelectionChange (k + 1)) := by omega
    simp [PhaseEvolution.selectedBoundary, hbirth, hnot]
  exact ⟨hnew _ (evolution_split_birth k hsplit).1, hnew _ (evolution_split_birth k hsplit).2⟩

/-- A persistent ray whose nominal color alternates is selected at one of two consecutive layers. -/
theorem selected_or_double_of_nominal (F : PhaseEvolution) (hmono : Monotone F.phases)
    (hnominal : ∀ k a, a ∈ F.phases k → F.nominalAt (k + 1) a ≠ F.nominalAt k a)
    (k : ℕ) {a : ℚ} (ha : a ∈ F.phases k) :
    F.selectedBoundary k a ∨ F.selectedBoundary (k + 1) a := by  classical
  by_cases hselected : F.selectedBoundary k a
  · exact Or.inl hselected
  · right
    have ha' := hmono (Nat.le_succ k) ha
    have hbirth := F.rayBirth_le ha
    refine ⟨ha', ?_⟩
    by_cases hsame : PhaseEvolution.lastSelectionChange (k + 1) = PhaseEvolution.lastSelectionChange k
    · have hnot : ¬ (if stageOperation (PhaseEvolution.lastSelectionChange k) = some .changeSelections ∧
          F.rayBirth a ≤ stageExponent (PhaseEvolution.lastSelectionChange k) then
        k ≤ stageExponent (PhaseEvolution.lastSelectionChange k) + 1 ∨
          F.nominalAt k a = PhaseEvolution.nextHeightColor (PhaseEvolution.lastSelectionChange k)
        else if F.rayBirth a = 0 then k % 2 = 0 else (k - F.rayBirth a) % 2 = 1) :=
        fun h => hselected ⟨ha, h⟩
      change (if stageOperation (PhaseEvolution.lastSelectionChange (k + 1)) = some .changeSelections ∧
          F.rayBirth a ≤ stageExponent (PhaseEvolution.lastSelectionChange (k + 1)) then
        k + 1 ≤ stageExponent (PhaseEvolution.lastSelectionChange (k + 1)) + 1 ∨
          F.nominalAt (k + 1) a = PhaseEvolution.nextHeightColor (PhaseEvolution.lastSelectionChange (k + 1))
        else if F.rayBirth a = 0 then (k + 1) % 2 = 0 else (k + 1 - F.rayBirth a) % 2 = 1)
      rw [hsame]
      by_cases hactive : stageOperation (PhaseEvolution.lastSelectionChange k) = some .changeSelections ∧
          F.rayBirth a ≤ stageExponent (PhaseEvolution.lastSelectionChange k)
      · simp only [ite_eq_left hactive] at hnot ⊢
        have hcolor := (not_or.mp hnot).2
        have hne := hnominal k a ha
        right
        cases hcur : F.nominalAt k a <;> cases hnext : F.nominalAt (k + 1) a <;>
          cases htarget : PhaseEvolution.nextHeightColor (PhaseEvolution.lastSelectionChange k) <;> simp_all
      · simp only [ite_eq_right hactive] at hnot ⊢
        by_cases hz : F.rayBirth a = 0
        · simp only [ite_eq_left hz] at hnot ⊢
          omega
        · simp only [ite_eq_right hz] at hnot ⊢
          omega
    · rcases layerStage_succ k with hstage | ⟨hstage, htime⟩
      · apply False.elim
        apply hsame
        unfold PhaseEvolution.lastSelectionChange
        rw [hstage]
      · have hlast : PhaseEvolution.lastSelectionChange (k + 1) =
            if stageOperation (layerStage k + 1) = some .changeSelections then layerStage k + 1
            else PhaseEvolution.lastSelectionChange k := by
          unfold PhaseEvolution.lastSelectionChange
          rw [hstage, Nat.findGreatest_succ]
        have hs : stageOperation (layerStage k + 1) = some .changeSelections := by
          by_contra h
          rw [ite_eq_right h] at hlast
          exact hsame hlast
        rw [ite_eq_left hs] at hlast
        rw [hstage] at htime
        change (if stageOperation (PhaseEvolution.lastSelectionChange (k + 1)) = some .changeSelections ∧
            F.rayBirth a ≤ stageExponent (PhaseEvolution.lastSelectionChange (k + 1)) then
          k + 1 ≤ stageExponent (PhaseEvolution.lastSelectionChange (k + 1)) + 1 ∨ _
          else if F.rayBirth a = 0 then (k + 1) % 2 = 0 else _)
        simp [hlast, hs, show F.rayBirth a ≤ stageExponent (layerStage k + 1) by omega,
          show k + 1 ≤ stageExponent (layerStage k + 1) + 1 by omega]


/-- Every existing boundary or its double is selected. -/
theorem evolution_selected_or_double (k : ℕ) {a : ℚ} (ha : a ∈ evolution.phases k) :
    evolution.selectedBoundary k a ∨ evolution.selectedBoundary (k + 1) a := by
  exact selected_or_double_of_nominal evolution evolution_phases_monotone
    (fun k _ ha => evolution_nominalAt_succ_ne k ha) k ha

end PhaseGrid
end Erdos197Density

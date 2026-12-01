import Erdos197Density.TransitionUpper
import Erdos197Density.OperationGeometry
import Erdos197Density.HeightExclusion

namespace Erdos197Density.PhaseGrid

theorem transitionPointsAt_stage {s n : ℕ} (hn : n ∈ evolution.transitionPointsAt s) :
    stageOperation s = some .split := by
  obtain ⟨k, a, b, hstage, hchild, _⟩ := hn
  have hs := evolution_child_stage k a b hchild
  simpa only [hstage] using hs

/-- The split part of the transferred-upper classification, for the actual exceptional set. -/
theorem eventually_transition_upper_same_group :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ x y z : ℕ,
      x ∈ evolution.transferred → y ∈ evolution.transferred → z ∈ evolution.transferred →
      4 ≤ x → x < y → x + z = 2 * y →
      (y ∈ evolution.transitionPointsAt s ∨ z ∈ evolution.transitionPointsAt s) →
      x ∈ evolution.rawGroupSupport (.operation s) ∧
        y ∈ evolution.rawGroupSupport (.operation s) ∧ z ∈ evolution.rawGroupSupport (.operation s) := by
  obtain ⟨s₀, hs₀⟩ := eventually_no_transition_upper
  refine ⟨s₀, ?_⟩
  intro s hs x y z hx hy hz hx4 hxy hap hupper
  have hstage : stageOperation s = some .split := by
    rcases hupper with hyT | hzT
    · exact transitionPointsAt_stage hyT
    · exact transitionPointsAt_stage hzT
  have hupper' : y ∈ evolution.heightPointsAt s ∪ evolution.transitionPointsAt s ∨
      z ∈ evolution.heightPointsAt s ∪ evolution.transitionPointsAt s :=
    hupper.elim (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (Or.inr h))
  obtain ⟨hytype, hztype, hygroup, hzgroup, hxgroup | hxold⟩ :=
    transferred_upper_localization (Or.inl hstage) hx hy hz hx4 hxy hap hupper'
  · exact ⟨hxgroup, hygroup, hzgroup⟩
  · have hyGT : y ∈ evolution.boundaryPoints ∪ evolution.transitionPointsAt s := by
      simpa only [evolution.heightPointsAt_empty_at_split hstage, Set.empty_union] using hytype
    have hzGT : z ∈ evolution.boundaryPoints ∪ evolution.transitionPointsAt s := by
      simpa only [evolution.heightPointsAt_empty_at_split hstage, Set.empty_union] using hztype
    exact (hs₀ s hs x y z (by omega) hxy hap hxold hyGT hzGT hupper).elim

theorem eventually_height_upper_same_group :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ color : PrincipalColor,
      stageOperation s = some (.increaseHeight color) → ∀ x y z : ℕ,
      x ∈ evolution.transferred → y ∈ evolution.transferred → z ∈ evolution.transferred →
      4 ≤ x → x < y → x + z = 2 * y →
      (y ∈ evolution.heightPointsAt s ∨ z ∈ evolution.heightPointsAt s) →
      x ∈ evolution.rawGroupSupport (.operation s) ∧
        y ∈ evolution.rawGroupSupport (.operation s) ∧ z ∈ evolution.rawGroupSupport (.operation s) := by
  obtain ⟨s₀, hs₀⟩ := eventually_no_height_upper
  refine ⟨s₀, ?_⟩
  intro s hs color hstage x y z hx hy hz hx4 hxy hap hupper
  have hupper' : y ∈ evolution.heightPointsAt s ∪ evolution.transitionPointsAt s ∨
      z ∈ evolution.heightPointsAt s ∪ evolution.transitionPointsAt s :=
    hupper.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))
  obtain ⟨hytype, hztype, hygroup, hzgroup, hxgroup | hxold⟩ :=
    transferred_upper_localization (Or.inr ⟨color, hstage⟩) hx hy hz hx4 hxy hap hupper'
  · exact ⟨hxgroup, hygroup, hzgroup⟩
  · have hyGH : y ∈ evolution.boundaryPoints ∪ evolution.heightPointsAt s := by
      simpa only [transitionPointsAt_empty_at_height hstage, Set.union_empty] using hytype
    have hzGH : z ∈ evolution.boundaryPoints ∪ evolution.heightPointsAt s := by
      simpa only [transitionPointsAt_empty_at_height hstage, Set.union_empty] using hztype
    exact (hs₀ s hs color hstage x y z (by omega) hxy hap hxold hyGH hzGH hupper).elim

/-- Lemma transferred-upper for the actual construction, on a fixed numerical tail. -/
theorem eventually_transferred_upper_same_group :
    ∃ X₀ : ℕ, ∀ x y z : ℕ, X₀ ≤ x →
      x ∈ evolution.transferred → y ∈ evolution.transferred → z ∈ evolution.transferred →
      x < y → x + z = 2 * y →
      (y ∉ evolution.boundaryPoints ∨ z ∉ evolution.boundaryPoints) →
      ∃ s : ℕ, PhaseEvolution.isTransferStage s ∧
        x ∈ evolution.rawGroupSupport (.operation s) ∧
          y ∈ evolution.rawGroupSupport (.operation s) ∧ z ∈ evolution.rawGroupSupport (.operation s) := by
  obtain ⟨H, hH⟩ := eventually_height_upper_same_group
  obtain ⟨T, hT⟩ := eventually_transition_upper_same_group
  let N := max H T
  refine ⟨max 4 (stageBoundary (N + 3)), ?_⟩
  intro x y z hlarge hx hy hz hxy hap hnonG
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hlarge
  have hxN : stageBoundary (N + 3) ≤ x := (le_max_right _ _).trans hlarge
  have hyz : y < z := by omega
  have hex : ∃ s : ℕ, PhaseEvolution.isTransferStage s ∧
      (y ∈ evolution.heightPointsAt s ∪ evolution.transitionPointsAt s ∨
        z ∈ evolution.heightPointsAt s ∪ evolution.transitionPointsAt s) := by
    rcases hnonG with hynot | hznot
    · obtain ⟨s, hs, hys⟩ := non_boundary_has_operation hy hynot
      exact ⟨s, hs, Or.inl hys⟩
    · obtain ⟨s, hs, hzs⟩ := non_boundary_has_operation hz hznot
      exact ⟨s, hs, Or.inr hzs⟩
  obtain ⟨s, hs, hupper⟩ := hex
  have hNs : N ≤ s := by
    by_contra h
    have hstage : s + 3 ≤ N + 3 := by omega
    have hbound := stageBoundary_strictMono.monotone hstage
    rcases hupper with hys | hzs
    · have hpoint := evolution.operation_point_bounds hs hys
      omega
    · have hpoint := evolution.operation_point_bounds hs hzs
      omega
  refine ⟨s, hs, ?_⟩
  rcases hs with hsplit | ⟨color, hheight⟩
  · have hTupper : y ∈ evolution.transitionPointsAt s ∨ z ∈ evolution.transitionPointsAt s := by
      simpa only [evolution.heightPointsAt_empty_at_split hsplit, Set.empty_union] using hupper
    exact hT s ((le_max_right _ _).trans hNs) x y z hx hy hz hx4 hxy hap hTupper
  · have hHupper : y ∈ evolution.heightPointsAt s ∨ z ∈ evolution.heightPointsAt s := by
      simpa only [transitionPointsAt_empty_at_height hheight, Set.union_empty] using hupper
    exact hH s ((le_max_left _ _).trans hNs) color hheight x y z hx hy hz hx4 hxy hap hHupper

end Erdos197Density.PhaseGrid

import Erdos197Density.BoundaryGeometry
import Erdos197Density.StageScales

namespace Erdos197Density
namespace PhaseEvolution

theorem transferStage_mod_twenty {s : ℕ} (hs : isTransferStage s) : s % 20 = 0 := by
  rcases hs with hs | ⟨color, hs⟩ <;>
    unfold stageOperation at hs <;> split_ifs at hs <;> simp_all <;> omega

theorem transferStages_separated {s t : ℕ} (hs : isTransferStage s) (ht : isTransferStage t)
    (hne : s ≠ t) : s + 20 ≤ t ∨ t + 20 ≤ s := by
  have hsmod := transferStage_mod_twenty hs
  have htmod := transferStage_mod_twenty ht
  omega

theorem operation_point_bounds (F : PhaseEvolution) {s n : ℕ} (hs : isTransferStage s)
    (hn : n ∈ F.heightPointsAt s ∪ F.transitionPointsAt s) :
    stageBoundary (s - 3) ≤ n ∧ n < stageBoundary (s + 3) := by
  have hs20 := transferStage_ge s hs
  rcases hn with hn | hn
  · obtain ⟨_, color, _, hlow, hhigh, _⟩ := hn
    have hn0 : n ≠ 0 := by
      intro hz
      simp [hz, layer, layerStage_zero] at hlow
      omega
    exact ⟨point_stage_lower hn0 hlow, point_lt_stageBoundary hhigh⟩
  · obtain ⟨k, a, b, hstage, _, hlow, hhigh, _⟩ := hn
    have hklo := layerStage_lower k
    have hkhi := layerStage_upper k
    rw [hstage] at hklo hkhi
    have hstageLow : stageBoundary s ≤ n :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) hklo).trans hlow
    have hstageHigh : n < stageBoundary (s + 1) :=
      hhigh.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k + 1 ≤ stageExponent (s + 1)))
    exact ⟨(stageBoundary_strictMono.monotone (by omega : s - 3 ≤ s)).trans hstageLow,
      hstageHigh.trans_le (stageBoundary_strictMono.monotone (by omega : s + 1 ≤ s + 3))⟩

theorem operation_point_subset_raw (F : PhaseEvolution) {s n : ℕ} (hs : isTransferStage s)
    (hn : n ∈ F.heightPointsAt s ∪ F.transitionPointsAt s) :
    n ∈ F.rawGroupSupport (.operation s) := by
  classical
  simpa only [rawGroupSupport, ite_eq_left hs, Set.mem_union] using Or.inl hn

end PhaseEvolution

namespace PhaseGrid

theorem non_boundary_has_operation {n : ℕ} (hn : n ∈ evolution.transferred)
    (hG : n ∉ evolution.boundaryPoints) :
    ∃ s : ℕ, PhaseEvolution.isTransferStage s ∧
      n ∈ evolution.heightPointsAt s ∪ evolution.transitionPointsAt s := by
  rcases hn with (hn | hn) | hn
  · exact (hG hn).elim
  · obtain ⟨k, a, b, hchild, hlo, hhi, hleft, hright⟩ := hn
    refine ⟨layerStage k, Or.inl (evolution_child_stage k a b hchild), Or.inr ?_⟩
    exact ⟨k, a, b, rfl, hchild, hlo, hhi, hleft, hright⟩
  · obtain ⟨hG', s, color, hs, hlo, hhi, hc, ha, hright⟩ := hn
    exact ⟨s, Or.inr ⟨color, hs⟩, Or.inl ⟨hG', color, hs, hlo, hhi, hc, ha, hright⟩⟩

theorem operation_upper_window {s x y z : ℕ} (hs : PhaseEvolution.isTransferStage s)
    (hx : 0 < x) (hxy : x < y) (hap : x + z = 2 * y)
    (hupper : y ∈ evolution.heightPointsAt s ∪ evolution.transitionPointsAt s ∨
      z ∈ evolution.heightPointsAt s ∪ evolution.transitionPointsAt s) :
    (stageBoundary (s - 4) ≤ y ∧ y < stageBoundary (s + 4)) ∧
      (stageBoundary (s - 4) ≤ z ∧ z < stageBoundary (s + 4)) := by
  have hs20 := PhaseEvolution.transferStage_ge s hs
  have hyz : y < z := by omega
  have hgapLow : 2 * stageBoundary (s - 4) ≤ stageBoundary (s - 3) := by
    have h := stageBoundary_gap (s - 4)
    rw [show s - 4 + 1 = s - 3 by omega] at h
    omega
  have hgapHigh : 2 * stageBoundary (s + 3) ≤ stageBoundary (s + 4) := by
    have h := stageBoundary_gap (s + 3)
    rw [show s + 3 + 1 = s + 4 by omega] at h
    omega
  rcases hupper with hupper | hupper
  · have hbounds := evolution.operation_point_bounds hs hupper
    constructor <;> constructor <;> omega
  · have hbounds := evolution.operation_point_bounds hs hupper
    constructor <;> constructor <;> omega

theorem boundaryInterval_range_of_operation_window {s n k : ℕ} {a : ℚ}
    (hs : PhaseEvolution.isTransferStage s) (hinterval : n ∈ evolution.boundaryInterval k a)
    (hlow : stageBoundary (s - 4) ≤ n) (hhigh : n < stageBoundary (s + 4)) :
    PhaseEvolution.inOperationRange s k a := by
  have hs20 := PhaseEvolution.transferStage_ge s hs
  have hnbound := (evolution.boundaryInterval_center_bounds evolution_phase_bounds hinterval).2
  have hself : s - 4 ≤ stageBoundary (s - 4) := stageBoundary_strictMono.le_apply
  have hn4 : 4 ≤ n := by omega
  have hn4R : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hcenter2 : (2 : ℝ) ≤ PhaseEvolution.boundaryCenter k a := by linarith
  have hcenterbound := evolution.boundaryInterval_center_lower hinterval hcenter2
  have hgapLow : 2 * stageBoundary (s - 5) ≤ stageBoundary (s - 4) := by
    have h := stageBoundary_gap (s - 5)
    rw [show s - 5 + 1 = s - 4 by omega] at h
    omega
  have hgapHigh : 2 * stageBoundary (s + 4) ≤ stageBoundary (s + 5) := by
    have h := stageBoundary_gap (s + 4)
    rw [show s + 4 + 1 = s + 5 by omega] at h
    omega
  have hlowR : (stageBoundary (s - 4) : ℝ) ≤ n := by exact_mod_cast hlow
  have hhighR : (n : ℝ) < stageBoundary (s + 4) := by exact_mod_cast hhigh
  have hgapLowR : (2 : ℝ) * stageBoundary (s - 5) ≤ stageBoundary (s - 4) := by exact_mod_cast hgapLow
  have hgapHighR : (2 : ℝ) * stageBoundary (s + 4) ≤ stageBoundary (s + 5) := by exact_mod_cast hgapHigh
  have hloR : (stageBoundary (s - 5) : ℝ) ≤ PhaseEvolution.boundaryCenter k a := by linarith
  have hhiR : (PhaseEvolution.boundaryCenter k a : ℝ) < stageBoundary (s + 5) := by linarith
  exact ⟨by exact_mod_cast hloR, by exact_mod_cast hhiR⟩

theorem operation_window_point {s n : ℕ} (hs : PhaseEvolution.isTransferStage s)
    (hn : n ∈ evolution.transferred)
    (hlow : stageBoundary (s - 4) ≤ n) (hhigh : n < stageBoundary (s + 4)) :
    n ∈ evolution.boundaryPoints ∪ (evolution.heightPointsAt s ∪ evolution.transitionPointsAt s) ∧
      n ∈ evolution.rawGroupSupport (.operation s) := by
  classical
  by_cases hG : n ∈ evolution.boundaryPoints
  · obtain ⟨k, a, hselected, hwidth⟩ := hG
    have hinterval : n ∈ evolution.boundaryInterval k a :=
      ⟨hselected, by simpa [PhaseEvolution.boundaryCenter] using hwidth⟩
    have hrange := boundaryInterval_range_of_operation_window hs hinterval hlow hhigh
    refine ⟨Or.inl ⟨k, a, hselected, hwidth⟩, ?_⟩
    simp only [PhaseEvolution.rawGroupSupport, ite_eq_left hs, Set.mem_union]
    exact Or.inr ⟨k, a, hrange, hinterval⟩
  · obtain ⟨t, ht, hnt⟩ := non_boundary_has_operation hn hG
    have hbounds := evolution.operation_point_bounds ht hnt
    have hts : t = s := by
      by_contra hne
      rcases PhaseEvolution.transferStages_separated hs ht (Ne.symm hne) with hst | hts
      · have hidx : s + 4 ≤ t - 3 := by omega
        have hbound := stageBoundary_strictMono.monotone hidx
        omega
      · have hidx : t + 3 ≤ s - 4 := by omega
        have hbound := stageBoundary_strictMono.monotone hidx
        omega
    subst t
    exact ⟨Or.inr hnt, evolution.operation_point_subset_raw hs hnt⟩

theorem outside_operation_is_old {s x y : ℕ} (hs : PhaseEvolution.isTransferStage s)
    (hx : x ∈ evolution.transferred) (hx4 : 4 ≤ x) (hxy : x < y)
    (hyhigh : y < stageBoundary (s + 4))
    (houtside : x ∉ evolution.rawGroupSupport (.operation s)) : x ≤ 2 * stageBoundary (s - 5) := by
  classical
  by_cases hG : x ∈ evolution.boundaryPoints
  · obtain ⟨k, a, hselected, hwidth⟩ := hG
    have hinterval : x ∈ evolution.boundaryInterval k a :=
      ⟨hselected, by simpa [PhaseEvolution.boundaryCenter] using hwidth⟩
    have hxbound := (evolution.boundaryInterval_center_bounds evolution_phase_bounds hinterval).2
    have hx4R : (4 : ℝ) ≤ x := by exact_mod_cast hx4
    have hc2 : (2 : ℝ) ≤ PhaseEvolution.boundaryCenter k a := by linarith
    have hcbound := evolution.boundaryInterval_center_lower hinterval hc2
    have hgap : 2 * stageBoundary (s + 4) ≤ stageBoundary (s + 5) := by
      have h := stageBoundary_gap (s + 4)
      rw [show s + 4 + 1 = s + 5 by omega] at h
      omega
    have hgapR : (2 : ℝ) * stageBoundary (s + 4) ≤ stageBoundary (s + 5) := by exact_mod_cast hgap
    have hxhighR : (x : ℝ) < stageBoundary (s + 4) := by exact_mod_cast hxy.trans hyhigh
    have hcHigh : PhaseEvolution.boundaryCenter k a < (stageBoundary (s + 5) : ℚ) := by
      exact_mod_cast (by linarith : (PhaseEvolution.boundaryCenter k a : ℝ) < stageBoundary (s + 5))
    have hcLow : PhaseEvolution.boundaryCenter k a < (stageBoundary (s - 5) : ℚ) := by
      by_contra h
      apply houtside
      simp only [PhaseEvolution.rawGroupSupport, ite_eq_left hs, Set.mem_union]
      exact Or.inr ⟨k, a, ⟨le_of_not_gt h, hcHigh⟩, hinterval⟩
    have hcLowR : (PhaseEvolution.boundaryCenter k a : ℝ) < stageBoundary (s - 5) := by exact_mod_cast hcLow
    exact_mod_cast (by linarith : (x : ℝ) ≤ 2 * stageBoundary (s - 5))
  · obtain ⟨t, ht, hxt⟩ := non_boundary_has_operation hx hG
    have hbounds := evolution.operation_point_bounds ht hxt
    have hne : s ≠ t := by
      intro heq
      subst t
      exact houtside (evolution.operation_point_subset_raw hs hxt)
    rcases PhaseEvolution.transferStages_separated hs ht hne with hst | hts
    · have hidx : s + 4 ≤ t - 3 := by omega
      have hbound := stageBoundary_strictMono.monotone hidx
      omega
    · have hidx : t + 3 ≤ s - 5 := by omega
      have hbound := stageBoundary_strictMono.monotone hidx
      omega

/-- The common localization used by the height and split transferred-upper arguments. -/
theorem transferred_upper_localization {s x y z : ℕ} (hs : PhaseEvolution.isTransferStage s)
    (hx : x ∈ evolution.transferred) (hy : y ∈ evolution.transferred) (hz : z ∈ evolution.transferred)
    (hx4 : 4 ≤ x) (hxy : x < y) (hap : x + z = 2 * y)
    (hupper : y ∈ evolution.heightPointsAt s ∪ evolution.transitionPointsAt s ∨
      z ∈ evolution.heightPointsAt s ∪ evolution.transitionPointsAt s) :
    y ∈ evolution.boundaryPoints ∪ (evolution.heightPointsAt s ∪ evolution.transitionPointsAt s) ∧
      z ∈ evolution.boundaryPoints ∪ (evolution.heightPointsAt s ∪ evolution.transitionPointsAt s) ∧
      y ∈ evolution.rawGroupSupport (.operation s) ∧ z ∈ evolution.rawGroupSupport (.operation s) ∧
      (x ∈ evolution.rawGroupSupport (.operation s) ∨ x ≤ 2 * stageBoundary (s - 5)) := by
  have hwindow := operation_upper_window hs (by omega) hxy hap hupper
  have hygroup := operation_window_point hs hy hwindow.1.1 hwindow.1.2
  have hzgroup := operation_window_point hs hz hwindow.2.1 hwindow.2.2
  refine ⟨hygroup.1, hzgroup.1, hygroup.2, hzgroup.2, ?_⟩
  by_cases hxgroup : x ∈ evolution.rawGroupSupport (.operation s)
  · exact Or.inl hxgroup
  · exact Or.inr (outside_operation_is_old hs hx hx4 hxy hwindow.1.2 hxgroup)

end PhaseGrid
end Erdos197Density

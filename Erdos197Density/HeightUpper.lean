import Erdos197Density.HeightNeighborhood
import Erdos197Density.OperationGeometry

namespace Erdos197Density
namespace PhaseEvolution

theorem heightPointsAt_nominal_color (F : PhaseEvolution) {s n : ℕ} {color : PrincipalColor}
    (hs : stageOperation s = some (.increaseHeight color)) (hn : n ∈ F.heightPointsAt s) :
    F.nominalColor n = color := by
  obtain ⟨_, c, hc, _, _, hnominal, _⟩ := hn
  have heq : c = color := by
    symm
    simpa only [hs, Option.some.injEq, StageOperation.increaseHeight.injEq] using hc
  simpa only [heq] using hnominal

end PhaseEvolution

namespace PhaseGrid

theorem transitionPointsAt_empty_at_height {s : ℕ} {color : PrincipalColor}
    (hs : stageOperation s = some (.increaseHeight color)) : evolution.transitionPointsAt s = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro n ⟨k, a, b, hstage, hchild, _⟩
  have hsplit := evolution_child_stage k a b hchild
  rw [hstage, hs] at hsplit
  cases hsplit

theorem boundary_layerStage_of_range {s k : ℕ} {a : ℚ}
    (ha : a ∈ evolution.phases k) (hrange : PhaseEvolution.inOperationRange s k a) :
    s - 5 ≤ layerStage k ∧ layerStage k < s + 5 := by
  have hph := evolution_phase_bounds k a ha
  have hlo : (2 : ℚ) ^ stageExponent (s - 5) ≤ a * (2 : ℚ) ^ k := by
    simpa only [stageBoundary, Nat.cast_pow, Nat.cast_ofNat, PhaseEvolution.boundaryCenter, mul_comm]
      using hrange.1
  have hidx := phase_exponent_le_of_le (a := 1) (by norm_num) hph.2 (by simpa using hlo)
  have hlow := (stageExponent_le_iff_le_layerStage _ _).mp hidx
  have hhi : a * (2 : ℚ) ^ k < (2 : ℚ) ^ stageExponent (s + 5) := by
    simpa only [stageBoundary, Nat.cast_pow, Nat.cast_ofNat, PhaseEvolution.boundaryCenter, mul_comm]
      using hrange.2
  have hpow : (2 : ℚ) ^ k ≤ a * (2 : ℚ) ^ k := by
    nlinarith [show (0 : ℚ) < 2 ^ k by positivity]
  refine ⟨hlow, ?_⟩
  by_contra h
  have hstage : s + 5 ≤ layerStage k := by omega
  have hk := (stageExponent_le_iff_le_layerStage _ _).mpr hstage
  have hbound := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hk
  linarith

theorem selected_boundary_nominal_near_height {s k : ℕ} {color : PrincipalColor} {a : ℚ}
    (hs : stageOperation s = some (.increaseHeight color))
    (hrange : PhaseEvolution.inOperationRange s k a)
    (hselected : evolution.selectedBoundary k a) : evolution.nominalAt k a = color := by
  have hstage := boundary_layerStage_of_range hselected.1 hrange
  exact (evolution_selected_near_height hs (by omega) (by omega) hselected.1).mp hselected

theorem selected_double_nominal_near_height {s k : ℕ} {color : PrincipalColor} {a : ℚ}
    (hs : stageOperation s = some (.increaseHeight color))
    (hrange : PhaseEvolution.inOperationRange s k a)
    (hselected : evolution.selectedBoundary k a) : evolution.nominalAt (k + 1) a ≠ color := by
  have hnominal := selected_boundary_nominal_near_height hs hrange hselected
  simpa only [hnominal] using evolution_nominalAt_succ_ne k hselected.1

theorem nominal_boundary_selected_near_height {s k : ℕ} {color : PrincipalColor} {a : ℚ}
    (hs : stageOperation s = some (.increaseHeight color))
    (ha : a ∈ evolution.phases k) (hrange : PhaseEvolution.inOperationRange s k a)
    (hnominal : evolution.nominalAt k a = color) : evolution.selectedBoundary k a := by
  have hstage := boundary_layerStage_of_range ha hrange
  exact (evolution_selected_near_height hs (by omega) (by omega) ha).mpr hnominal

theorem previous_boundary_near_height {s k : ℕ} {color : PrincipalColor} {a : ℚ}
    (hs : stageOperation s = some (.increaseHeight color))
    (hrange : PhaseEvolution.inOperationRange s k a)
    (hselected : evolution.selectedBoundary k a) :
    ∃ j : ℕ, k = j + 1 ∧ a ∈ evolution.phases j ∧ evolution.nominalAt j a ≠ color ∧
      PhaseEvolution.boundaryCenter j a = PhaseEvolution.boundaryCenter k a / 2 := by
  have hsprop := height_stage_properties hs
  have hstage := boundary_layerStage_of_range hselected.1 hrange
  have hkbound := (stageExponent_le_iff_le_layerStage _ _).mpr hstage.1
  have hbase : stageExponent (s - 20 + 1) ≤ stageExponent (s - 5) :=
    stageExponent_strictMono.monotone (by omega)
  have hgap : stageExponent (s - 20) + 2 ≤ stageExponent (s - 20 + 1) := by
    rw [stageExponent]
    have := stageLength_ge (s - 20)
    omega
  have hkpos : 0 < k := by omega
  have hjlow : stageExponent (s - 20) ≤ k - 1 := by omega
  have hjstage := (stageExponent_le_iff_le_layerStage _ _).mp hjlow
  have hjupper : layerStage (k - 1) ≤ s + 19 :=
    (layerStage_monotone (Nat.sub_le _ _)).trans (by omega)
  have hgridprev := evolution_phases_near_height hs hjstage hjupper
  have hgridk := evolution_phases_near_height hs (by omega) (by omega : layerStage k ≤ s + 19)
  have haprev : a ∈ evolution.phases (k - 1) := by
    rw [hgridprev, ← hgridk]
    exact hselected.1
  have hnominal := selected_boundary_nominal_near_height hs hrange hselected
  have hne := evolution_nominalAt_succ_ne (k - 1) haprev
  have hidx : k - 1 + 1 = k := by omega
  rw [hidx, hnominal] at hne
  refine ⟨k - 1, by omega, haprev, Ne.symm hne, ?_⟩
  have hpow : (2 : ℚ) ^ k = 2 ^ (k - 1) * 2 := by
    conv_lhs => rw [← hidx, pow_succ]
  unfold PhaseEvolution.boundaryCenter
  rw [hpow]
  field_simp

theorem eventually_old_point_small_for_height : ∀ᶠ s : ℕ in Filter.atTop,
    ∀ v : ℝ, (stageBoundary (s - 4) : ℝ) ≤ v →
      2 * stageBoundary (s - 5) < boundaryWidth v := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (stageBoundary_absorbed_by_width 2 (by norm_num))
  apply Filter.eventually_atTop.mpr
  refine ⟨N + 5, ?_⟩
  intro s hs v hv
  have hidx : N ≤ s - 5 := by omega
  have hbound : (stageBoundary (s - 5 + 1) : ℝ) ≤ v := by
    simpa only [show s - 5 + 1 = s - 4 by omega] using hv
  exact hN (s - 5) hidx v hbound

end PhaseGrid
end Erdos197Density

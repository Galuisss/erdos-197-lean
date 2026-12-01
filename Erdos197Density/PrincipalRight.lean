import Erdos197Density.PrincipalLocal
import Erdos197Density.NominalRightEndpoint
import Erdos197Density.HeightGeometry

namespace Erdos197Density
namespace PhaseEvolution

theorem exists_rightEndpoint (F : PhaseEvolution) {n : ℕ} (_hn : 0 < n) :
    ∃ b : ℚ, F.rightEndpoint (layer n) (phase n) b := by
  classical
  have hphase : phase n < 2 := by
    unfold phase
    apply (div_lt_iff₀ (by positivity)).mpr
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [Nat.succ_eq_add_one, pow_succ] at h
    have hq : (n : ℚ) < (2 : ℚ) ^ layer n * 2 := by exact_mod_cast h
    simpa only [mul_comm] using hq
  let candidates := (insert 2 (F.phases (layer n))).filter (fun b => phase n < b)
  have hne : candidates.Nonempty := ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hphase⟩⟩
  refine ⟨candidates.min' hne, ?_⟩
  have hmem := Finset.min'_mem candidates hne
  refine ⟨(Finset.mem_filter.mp hmem).1, (Finset.mem_filter.mp hmem).2, ?_⟩
  intro c hc hnc
  exact Finset.min'_le candidates c (Finset.mem_filter.mpr ⟨hc, hnc⟩)

theorem same_rightEndpoint_same_stage (F : PhaseEvolution)
    (hone : ∀ k, (1 : ℚ) ∈ F.phases k)
    (hbounds : ∀ k a, a ∈ F.phases k → (1 : ℚ) ≤ a ∧ a < 2)
    {x z : ℕ} (hx : 0 < x) (hxz : x < z) {a c : ℚ}
    (hxa : F.rightEndpoint (layer x) (phase x) a)
    (hzc : F.rightEndpoint (layer z) (phase z) c)
    (heq : (2 : ℝ) ^ layer x * (a : ℝ) = (2 : ℝ) ^ layer z * (c : ℝ)) :
    layerStage (layer x) = layerStage (layer z) := by
  have hX := F.rightEndpoint_unique_physical hone hbounds hx hxa
  have hZ := F.rightEndpoint_unique_physical hone hbounds (by omega) hzc
  have hmon := pointStage_monotone hxz.le
  change layerStage (layer x) ≤ layerStage (layer z) at hmon
  by_contra h
  have hstage : layerStage (layer x) + 1 ≤ layerStage (layer z) := by omega
  have hboundZ := (stageBoundary_le_iff_le_pointStage (by omega : z ≠ 0) _).mpr hstage
  have hboundX : x < stageBoundary (layerStage (layer x) + 1) := point_lt_stageBoundary le_rfl
  have hboundary : F.physicalBoundary (stageBoundary (layerStage (layer x) + 1)) := by
    refine ⟨stageExponent (layerStage (layer x) + 1), 1, hone _, ?_⟩
    simp [stageBoundary]
  have hboundXR : (x : ℝ) < stageBoundary (layerStage (layer x) + 1) := by exact_mod_cast hboundX
  have hboundZR : (stageBoundary (layerStage (layer x) + 1) : ℝ) ≤ z := by exact_mod_cast hboundZ
  have hzRight : (z : ℝ) < (2 : ℝ) ^ layer x * (a : ℝ) := by simpa only [heq] using hZ.2.1
  have hident := hX.2.2 _ hboundary hboundXR (hboundZR.trans hzRight.le)
  linarith

theorem retained_changing_near_rightEndpoint (F : PhaseEvolution)
    (hone : ∀ k, (1 : ℚ) ∈ F.phases k)
    (hbounds : ∀ k a, a ∈ F.phases k → (1 : ℚ) ≤ a ∧ a < 2)
    {s n : ℕ} {color : PrincipalColor}
    (hs : stageOperation s = some (.increaseHeight color)) (hn : 0 < n)
    (hlo : s - 3 ≤ layerStage (layer n)) (hhi : layerStage (layer n) ≤ s + 2)
    (hcolor : F.nominalColor n = color) (hretained : n ∉ F.transferred)
    (hchanging : changingAddress color s n) :
    ∃ b : ℚ, F.rightEndpoint (layer n) (phase n) b ∧
      let D := (2 : ℝ) ^ layer n * (b : ℝ)
      D - 10 * boundaryWidth D ≤ n ∧ (n : ℝ) < D := by
  obtain ⟨b, hb⟩ := F.exists_rightEndpoint hn
  refine ⟨b, hb, ?_, ?_⟩
  · by_contra h
    have hnotG : n ∉ F.boundaryPoints := fun hG => hretained (Or.inl (Or.inl hG))
    have hH : n ∈ F.heightPointsAt s :=
      ⟨hnotG, color, hs, hlo, hhi, hcolor, hchanging, b, hb, lt_of_not_ge h⟩
    exact hretained (Or.inr (F.heightPointsAt_subset s hH))
  · exact (F.rightEndpoint_unique_physical hone hbounds hn hb).2.1

end PhaseEvolution

namespace PhaseGrid

private theorem colors_eq_of_avoid {a b c : PrincipalColor} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem physical_boundary_double_nominal_ne {D : ℝ} (hD : evolution.physicalBoundary D) :
    evolution.nominalColorReal (2 * D) ≠ evolution.nominalColorReal D := by
  obtain ⟨k, a, ha, hDa⟩ := hD
  have hDcenter : D = (PhaseEvolution.boundaryCenter k a : ℝ) := by
    simpa [PhaseEvolution.boundaryCenter] using hDa
  have hdoubleCenter : 2 * D = (PhaseEvolution.boundaryCenter (k + 1) a : ℝ) := by
    rw [hDcenter]
    simp [PhaseEvolution.boundaryCenter, pow_succ]
    ring
  rw [hdoubleCenter, hDcenter,
    evolution.nominalColorReal_boundaryCenter evolution_phase_bounds (evolution_phases_monotone (Nat.le_succ k) ha),
    evolution.nominalColorReal_boundaryCenter evolution_phase_bounds ha]
  exact evolution_nominalAt_succ_ne k ha

theorem retained_changing_near_rightEndpoint {s n : ℕ} {color : PrincipalColor}
    (hs : stageOperation s = some (.increaseHeight color)) (hn : 0 < n)
    (hlo : s - 3 ≤ layerStage (PhaseEvolution.layer n))
    (hhi : layerStage (PhaseEvolution.layer n) ≤ s + 2)
    (hcolor : evolution.nominalColor n = color) (hretained : n ∉ evolution.transferred)
    (hchanging : PhaseEvolution.changingAddress color s n) :
    ∃ b : ℚ, evolution.rightEndpoint (PhaseEvolution.layer n) (PhaseEvolution.phase n) b ∧
      let D := (2 : ℝ) ^ PhaseEvolution.layer n * (b : ℝ)
      D - 10 * boundaryWidth D ≤ n ∧ (n : ℝ) < D := by
  exact evolution.retained_changing_near_rightEndpoint evolution_one_mem evolution_phase_bounds
    hs hn hlo hhi hcolor hretained hchanging

/-- Progressions in the narrow left neighbourhoods of like-colored right endpoints stay in one stage. -/
theorem eventually_right_neighborhood_same_stage : ∃ X₀ : ℕ, ∀ x y z : ℕ,
    X₀ ≤ x → 0 < x → x < y → x + z = 2 * y → ∀ color : PrincipalColor,
      evolution.nominalColor y = color → evolution.nominalColor z = color →
      ∀ a b c : ℚ,
      evolution.rightEndpoint (PhaseEvolution.layer x) (PhaseEvolution.phase x) a →
      evolution.rightEndpoint (PhaseEvolution.layer y) (PhaseEvolution.phase y) b →
      evolution.rightEndpoint (PhaseEvolution.layer z) (PhaseEvolution.phase z) c →
      let U := (2 : ℝ) ^ PhaseEvolution.layer x * (a : ℝ)
      let V := (2 : ℝ) ^ PhaseEvolution.layer y * (b : ℝ)
      let W := (2 : ℝ) ^ PhaseEvolution.layer z * (c : ℝ)
      U - 10 * boundaryWidth U ≤ x → V - 10 * boundaryWidth V ≤ y → W - 10 * boundaryWidth W ≤ z →
      layerStage (PhaseEvolution.layer x) = layerStage (PhaseEvolution.layer y) ∧
        layerStage (PhaseEvolution.layer y) = layerStage (PhaseEvolution.layer z) := by
  obtain ⟨N, hN⟩ := exists_boundary_width_threshold 40 (by norm_num)
  refine ⟨2 ^ N, ?_⟩
  intro x y z hlarge hx hxy hap color hyColor hzColor a b c hxa hyb hzc
  dsimp only
  let U := (2 : ℝ) ^ PhaseEvolution.layer x * (a : ℝ)
  let V := (2 : ℝ) ^ PhaseEvolution.layer y * (b : ℝ)
  let W := (2 : ℝ) ^ PhaseEvolution.layer z * (c : ℝ)
  intro hstripU hstripV hstripW
  have hyz : y < z := by omega
  have hU := evolution.rightEndpoint_unique_physical evolution_one_mem evolution_phase_bounds hx hxa
  have hV := evolution.rightEndpoint_unique_physical evolution_one_mem evolution_phase_bounds (by omega) hyb
  have hW := evolution.rightEndpoint_unique_physical evolution_one_mem evolution_phase_bounds (by omega) hzc
  change evolution.physicalBoundary U ∧ (x : ℝ) < U ∧ _ at hU
  change evolution.physicalBoundary V ∧ (y : ℝ) < V ∧ _ at hV
  change evolution.physicalBoundary W ∧ (z : ℝ) < W ∧ _ at hW
  have hxyR : (x : ℝ) < y := by exact_mod_cast hxy
  have hyzR : (y : ℝ) < z := by exact_mod_cast hyz
  have hUV : U ≤ V := by
    by_contra h
    have hVU : V < U := lt_of_not_ge h
    have heq := hU.2.2 V hV.1 (hxyR.trans hV.2.1) hVU.le
    linarith
  have hVW : V ≤ W := by
    by_contra h
    have hWV : W < V := lt_of_not_ge h
    have heq := hV.2.2 W hW.1 (hyzR.trans hW.2.1) hWV.le
    linarith
  have hUW := hUV.trans hVW
  obtain ⟨i, p, hp, hUp⟩ := hU.1
  obtain ⟨j, q, hq, hVq⟩ := hV.1
  obtain ⟨k, r, hr, hWr⟩ := hW.1
  have hUp' : U = (PhaseEvolution.boundaryCenter i p : ℝ) := by
    simpa [PhaseEvolution.boundaryCenter] using hUp
  have hVq' : V = (PhaseEvolution.boundaryCenter j q : ℝ) := by
    simpa [PhaseEvolution.boundaryCenter] using hVq
  have hWr' : W = (PhaseEvolution.boundaryCenter k r : ℝ) := by
    simpa [PhaseEvolution.boundaryCenter] using hWr
  have hlargeR : (2 : ℝ) ^ N ≤ x := by exact_mod_cast hlarge
  have hiN := boundaryCenter_large_layer hp (by simpa only [hUp'] using hlargeR.trans hU.2.1.le)
  have hjN := boundaryCenter_large_layer hq (by simpa only [hVq'] using (hlargeR.trans hxyR.le).trans hV.2.1.le)
  have hkN := boundaryCenter_large_layer hr (by simpa only [hWr'] using
    ((hlargeR.trans hxyR.le).trans hyzR.le).trans hW.2.1.le)
  have hUtail : Real.exp (100 : ℝ) ≤ U := by simpa only [← hUp'] using (hN i hiN p hp).1
  have hVtail : Real.exp (100 : ℝ) ≤ V := by simpa only [← hVq'] using (hN j hjN q hq).1
  have hWtail := hN k hkN r hr
  have hWtail' : Real.exp (100 : ℝ) ≤ W := by simpa only [← hWr'] using hWtail.1
  have hwU := boundaryWidth_strictMonoOn.monotoneOn hUtail hWtail' hUW
  have hwV := boundaryWidth_strictMonoOn.monotoneOn hVtail hWtail' hVW
  have hbudget : 40 * boundaryWidth W ≤ (separationScale (evolutionExponent k) : ℝ) * W := by
    simpa only [← hWr'] using hWtail.2
  have hapR : (x : ℝ) + z = 2 * y := by exact_mod_cast hap
  have hnearR : |U + W - 2 * V| ≤ (separationScale (evolutionExponent k) : ℝ) * W := by
    apply abs_le.mpr
    constructor <;> linarith
  have hUWq : PhaseEvolution.boundaryCenter i p ≤ PhaseEvolution.boundaryCenter k r := by
    rw [hUp', hWr'] at hUW
    exact_mod_cast hUW
  have hVWq : PhaseEvolution.boundaryCenter j q ≤ PhaseEvolution.boundaryCenter k r := by
    rw [hVq', hWr'] at hVW
    exact_mod_cast hVW
  have hUVq : PhaseEvolution.boundaryCenter i p ≤ PhaseEvolution.boundaryCenter j q := by
    rw [hUp', hVq'] at hUV
    exact_mod_cast hUV
  have hik := phase_exponent_le_of_le (evolution_phase_bounds i p hp).1
    (evolution_phase_bounds k r hr).2 (by simpa [PhaseEvolution.boundaryCenter, mul_comm] using hUWq)
  have hjk := phase_exponent_le_of_le (evolution_phase_bounds j q hq).1
    (evolution_phase_bounds k r hr).2 (by simpa [PhaseEvolution.boundaryCenter, mul_comm] using hVWq)
  have hprays : PhaseEvolution.boundaryCenter i p ∈ rays (evolution.phases k) := by
    refine ⟨p, evolution_phases_monotone hik hp, (i : ℤ), ?_⟩
    simp [PhaseEvolution.boundaryCenter, mul_comm]
  have hqrays : PhaseEvolution.boundaryCenter j q ∈ rays (evolution.phases k) := by
    refine ⟨q, evolution_phases_monotone hjk hq, (j : ℤ), ?_⟩
    simp [PhaseEvolution.boundaryCenter, mul_comm]
  have hrrays : PhaseEvolution.boundaryCenter k r ∈ rays (evolution.phases k) := by
    refine ⟨r, hr, (k : ℤ), ?_⟩
    simp [PhaseEvolution.boundaryCenter, mul_comm]
  have hnear : |PhaseEvolution.boundaryCenter i p + PhaseEvolution.boundaryCenter k r -
      2 * PhaseEvolution.boundaryCenter j q| ≤
      separationScale (evolutionExponent k) * PhaseEvolution.boundaryCenter k r := by
    rw [hUp', hVq', hWr'] at hnearR
    exact_mod_cast hnearR
  have hsep := rays_near_ap (evolution_dyadic k) (evolution_phases_free k)
    hprays hqrays hrrays hUVq hVWq hnear
  rcases hsep with ⟨hUVeq, hVWeq⟩ | ⟨hdouble, _⟩
  · have hUWreal : U = W := by
      rw [hUp', hWr']
      exact_mod_cast hUVeq.trans hVWeq
    have hstage := evolution.same_rightEndpoint_same_stage evolution_one_mem evolution_phase_bounds
      hx (hxy.trans hyz) hxa hzc hUWreal
    have hxyStage := pointStage_monotone hxy.le
    have hyzStage := pointStage_monotone hyz.le
    change layerStage (PhaseEvolution.layer x) ≤ layerStage (PhaseEvolution.layer y) at hxyStage
    change layerStage (PhaseEvolution.layer y) ≤ layerStage (PhaseEvolution.layer z) at hyzStage
    constructor <;> omega
  · have hdoubleR : W = 2 * V := by
      rw [hWr', hVq']
      exact_mod_cast hdouble
    have hflip := physical_boundary_double_nominal_ne hV.1
    rw [← hdoubleR] at hflip
    have hbadY := evolution_rightEndpoint_opposite (by omega : 0 < y) hyb
    have hbadZ := evolution_rightEndpoint_opposite (by omega : 0 < z) hzc
    change evolution.nominalColorReal V ≠ evolution.nominalColor y at hbadY
    change evolution.nominalColorReal W ≠ evolution.nominalColor z at hbadZ
    rw [hyColor] at hbadY
    rw [hzColor] at hbadZ
    exact (hflip (colors_eq_of_avoid hbadZ hbadY)).elim

end PhaseGrid
end Erdos197Density

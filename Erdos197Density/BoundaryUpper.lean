import Erdos197Density.TransferredUpper

namespace Erdos197Density.PhaseGrid

theorem eventually_operation_point_small_for_later_boundary : ∀ᶠ s : ℕ in Filter.atTop,
    ∀ v : ℝ, (stageBoundary (s + 4) : ℝ) ≤ v →
      (stageBoundary (s + 3) : ℝ) < boundaryWidth v := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (stageBoundary_absorbed_by_width 1 (by norm_num))
  apply Filter.eventually_atTop.mpr
  refine ⟨N, ?_⟩
  intro s hs v hv
  have h := hN (s + 3) (by omega) v (by simpa only [show s + 3 + 1 = s + 4 by omega] using hv)
  simpa only [one_mul] using h

/-- A sufficiently small preceding point lies before every member of a change group. -/
theorem change_support_after_small_point {s k x : ℕ} {a : ℚ}
    (hs : stageOperation s = some .changeSelections)
    (ha : a ∈ evolution.phases k) (hrange : PhaseEvolution.inChangeRange s k)
    (hsmall : 512 * (x : ℝ) < 5 * (PhaseEvolution.boundaryCenter k a : ℝ)) :
    ∀ n : ℕ, n ∈ evolution.rawGroupSupport (.change s) → x < n := by
  classical
  have hs40 : 40 ≤ s := by
    have hmod := (change_stage_iff s).mp hs
    omega
  have hExp : s ≤ stageExponent s := stageExponent_strictMono.le_apply
  have hExp2 : 2 ≤ stageExponent s := by omega
  intro n hn
  simp only [PhaseEvolution.rawGroupSupport, ite_eq_left hs, Set.mem_ofPred_eq] at hn
  obtain ⟨l, c, hlrange, hnI⟩ := hn
  have haPhase := evolution_phase_bounds k a ha
  have hcPhase := evolution_phase_bounds l c hnI.1.1
  have hWupper : (PhaseEvolution.boundaryCenter k a : ℝ) < (2 : ℝ) ^ (stageExponent s + 4) := by
    have hq : PhaseEvolution.boundaryCenter k a < (2 : ℚ) ^ (stageExponent s + 4) := by
      have hphase : PhaseEvolution.boundaryCenter k a < (2 : ℚ) ^ (k + 1) := by
        unfold PhaseEvolution.boundaryCenter
        rw [pow_succ]
        nlinarith [show (0 : ℚ) < 2 ^ k by positivity]
      exact hphase.trans_le (pow_le_pow_right₀ (by norm_num) (show k + 1 ≤ stageExponent s + 4 from by
        have := hrange.2
        omega))
    exact_mod_cast hq
  have hClower : (2 : ℝ) ^ (stageExponent s - 2) ≤ (PhaseEvolution.boundaryCenter l c : ℝ) := by
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hlrange.1
    have hc : (2 : ℚ) ^ (stageExponent s - 2) ≤ PhaseEvolution.boundaryCenter l c := by
      unfold PhaseEvolution.boundaryCenter
      nlinarith [show (0 : ℚ) < 2 ^ l by positivity]
    exact_mod_cast hc
  have hpower : (2 : ℝ) ^ (stageExponent s + 4) = 64 * (2 : ℝ) ^ (stageExponent s - 2) := by
    rw [show stageExponent s + 4 = (stageExponent s - 2) + 6 by omega, pow_add]
    norm_num
    ring
  have hratio : (PhaseEvolution.boundaryCenter k a : ℝ) <
      64 * (PhaseEvolution.boundaryCenter l c : ℝ) := by rw [hpower] at hWupper; linarith
  have hl : 1 ≤ l := by have := hlrange.1; omega
  have hCtwo : (2 : ℝ) ≤ PhaseEvolution.boundaryCenter l c := by
    have hp : (2 : ℝ) ≤ (2 : ℝ) ^ (stageExponent s - 2) := by
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ stageExponent s - 2 by omega)
      simpa only [pow_one] using h
    exact hp.trans hClower
  have hw := boundaryWidth_le_quarter hCtwo
  have hnLower := (abs_le.mp hnI.2).1
  have hnR : (x : ℝ) < n := by linarith
  exact_mod_cast hnR

/-- Lemma boundary-upper for the actual construction on a fixed numerical tail. -/
theorem eventually_boundary_upper_classification :
    ∃ X₀ : ℕ, ∀ x y z : ℕ, X₀ ≤ x → x ∈ evolution.transferred →
      y ∈ evolution.boundaryPoints → z ∈ evolution.boundaryPoints → x < y → x + z = 2 * y →
      (∃ s : ℕ, PhaseEvolution.isTransferStage s ∧
        x ∈ evolution.rawGroupSupport (.operation s) ∧
          y ∈ evolution.rawGroupSupport (.operation s) ∧ z ∈ evolution.rawGroupSupport (.operation s)) ∨
      (∃ k : ℕ, ∃ a : ℚ, x ∈ evolution.boundaryInterval k a ∧
        y ∈ evolution.boundaryInterval k a ∧ z ∈ evolution.boundaryInterval k a) ∨
      (∃ s : ℕ, stageOperation s = some .changeSelections ∧
        y ∈ evolution.rawGroupSupport (.change s) ∧ z ∈ evolution.rawGroupSupport (.change s) ∧
          evolution.elementCenter y < evolution.elementCenter z ∧
          ∀ n : ℕ, n ∈ evolution.rawGroupSupport (.change s) → x < n) := by
  classical
  obtain ⟨XG, hG⟩ := eventually_boundary_progression_centers
  obtain ⟨N, hN⟩ := exists_boundary_geometry_threshold
  obtain ⟨XC, hC⟩ := eventually_elementCenter_eq
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp eventually_operation_point_small_for_later_boundary
  let X₀ := max 4 (max XG (max XC (max (2 ^ (N + 2)) (stageBoundary (S + 3)))))
  refine ⟨X₀, ?_⟩
  intro x y z hlarge hx hyG hzG hxy hap
  have hx4 : 4 ≤ x := by dsimp [X₀] at hlarge; omega
  have hxG : XG ≤ x := by dsimp [X₀] at hlarge; omega
  have hxC : XC ≤ x := by dsimp [X₀] at hlarge; omega
  have hxN : 2 ^ (N + 2) ≤ x := by dsimp [X₀] at hlarge; omega
  have hxS : stageBoundary (S + 3) ≤ x := by dsimp [X₀] at hlarge; omega
  have hyz : y < z := by omega
  obtain ⟨j, c, hselectedY, hwidthY⟩ := hyG
  obtain ⟨k, d, hselectedZ, hwidthZ⟩ := hzG
  have hyI : y ∈ evolution.boundaryInterval j c :=
    ⟨hselectedY, by simpa [PhaseEvolution.boundaryCenter] using hwidthY⟩
  have hzI : z ∈ evolution.boundaryInterval k d :=
    ⟨hselectedZ, by simpa [PhaseEvolution.boundaryCenter] using hwidthZ⟩
  have hjN := boundaryInterval_large_layer hyI (hxN.trans hxy.le)
  have hkN := boundaryInterval_large_layer hzI (hxN.trans (hxy.trans hyz).le)
  have hVW := boundary_centers_ordered hN hjN hkN hyI hzI hyz.le
  let V : ℝ := PhaseEvolution.boundaryCenter j c
  let W : ℝ := PhaseEvolution.boundaryCenter k d
  have hVWreal : V ≤ W := by dsimp [V, W]; exact_mod_cast hVW
  have hVtail := (hN j hjN c hselectedY.1).1
  have hWtail := hN k hkN d hselectedZ.1
  have hWpos : 0 < W := (Real.exp_pos 100).trans_le hWtail.1
  have hCenterLt : PhaseEvolution.boundaryCenter k d = 2 * PhaseEvolution.boundaryCenter j c →
      evolution.elementCenter y < evolution.elementCenter z := by
    intro hdouble
    rw [hC y (hxC.trans hxy.le) j c hyI, hC z (hxC.trans (hxy.trans hyz).le) k d hzI, hdouble]
    have hpos : (0 : ℚ) < PhaseEvolution.boundaryCenter j c := by
      unfold PhaseEvolution.boundaryCenter
      exact mul_pos (by positivity) (lt_of_lt_of_le (by norm_num) (evolution_phase_bounds j c hselectedY.1).1)
    linarith
  by_cases hxGpoint : x ∈ evolution.boundaryPoints
  · obtain ⟨i, a, hselectedX, hwidthX⟩ := hxGpoint
    have hxI : x ∈ evolution.boundaryInterval i a :=
      ⟨hselectedX, by simpa [PhaseEvolution.boundaryCenter] using hwidthX⟩
    have hcenters := hG x y z hxG hxy hap i j k a c d hxI hyI hzI
    rcases hcenters with ⟨hUV, hVW'⟩ | ⟨hdouble, hsmall⟩
    · obtain ⟨hij, hac⟩ := boundary_representation_eq hselectedX.1 hselectedY.1 hUV
      obtain ⟨hjk, hcd⟩ := boundary_representation_eq hselectedY.1 hselectedZ.1 hVW'
      subst j c k d
      exact Or.inr (Or.inl ⟨i, a, hxI, hyI, hzI⟩)
    · obtain ⟨s, hs, hyRange, hzRange⟩ :=
        doubled_selected_boundaries_change_range hselectedY hselectedZ hdouble
      have hxBound := (evolution.boundaryInterval_center_bounds evolution_phase_bounds hxI).2
      have hx4R : (4 : ℝ) ≤ x := by exact_mod_cast hx4
      have hUtwo : (2 : ℝ) ≤ PhaseEvolution.boundaryCenter i a := by linarith
      have hwU := boundaryWidth_le_quarter hUtwo
      have hxUpper := (abs_le.mp hxI.2).2
      have hsmallR : (PhaseEvolution.boundaryCenter i a : ℝ) < W / 128 := by
        dsimp [W]
        exact_mod_cast hsmall
      have hsmallPoint : 512 * (x : ℝ) < 5 * W := by linarith
      refine Or.inr (Or.inr ⟨s, hs, ?_, ?_, hCenterLt hdouble, ?_⟩)
      · simp only [PhaseEvolution.rawGroupSupport, ite_eq_left hs, Set.mem_ofPred_eq]
        exact ⟨j, c, hyRange, hyI⟩
      · simp only [PhaseEvolution.rawGroupSupport, ite_eq_left hs, Set.mem_ofPred_eq]
        exact ⟨k, d, hzRange, hzI⟩
      · exact change_support_after_small_point hs hselectedZ.1 hzRange hsmallPoint
  · obtain ⟨s, hs, hxOperation⟩ := non_boundary_has_operation hx hxGpoint
    have hxBounds := evolution.operation_point_bounds hs hxOperation
    have hxGroup := evolution.operation_point_subset_raw hs hxOperation
    have hsS : S ≤ s := by
      by_contra h
      have hbound := stageBoundary_strictMono.monotone (show s + 3 ≤ S + 3 by omega)
      omega
    by_cases hboth : y ∈ evolution.rawGroupSupport (.operation s) ∧
        z ∈ evolution.rawGroupSupport (.operation s)
    · exact Or.inl ⟨s, hs, hxGroup, hboth.1, hboth.2⟩
    · have hs20 := PhaseEvolution.transferStage_ge s hs
      have hgapLow : 2 * stageBoundary (s - 5) ≤ stageBoundary (s - 3) := by
        have h := stageBoundary_gap (s - 5)
        rw [show s - 5 + 1 = s - 4 by omega] at h
        have hm := stageBoundary_strictMono.monotone (show s - 4 ≤ s - 3 by omega)
        omega
      have hxLowR : (stageBoundary (s - 3) : ℝ) ≤ x := by exact_mod_cast hxBounds.1
      have hxHighR : (x : ℝ) < stageBoundary (s + 3) := by exact_mod_cast hxBounds.2
      have hxyR : (x : ℝ) < y := by exact_mod_cast hxy
      have hyzR : (y : ℝ) < z := by exact_mod_cast hyz
      have hgapLowR : (2 : ℝ) * stageBoundary (s - 5) ≤ stageBoundary (s - 3) := by exact_mod_cast hgapLow
      have hyCenter := (evolution.boundaryInterval_center_bounds evolution_phase_bounds hyI).2
      have hzCenter := (evolution.boundaryInterval_center_bounds evolution_phase_bounds hzI).2
      have hVlow : (stageBoundary (s - 5) : ℝ) ≤ V := by dsimp [V]; linarith
      have hWlow : (stageBoundary (s - 5) : ℝ) ≤ W := hVlow.trans hVWreal
      have hWlater : (stageBoundary (s + 5) : ℝ) ≤ W := by
        by_contra h
        have hWhigh : W < (stageBoundary (s + 5) : ℝ) := lt_of_not_ge h
        have hVhigh : V < (stageBoundary (s + 5) : ℝ) := hVWreal.trans_lt hWhigh
        have hyRange : PhaseEvolution.inOperationRange s j c := by
          constructor
          · dsimp [V] at hVlow; exact_mod_cast hVlow
          · dsimp [V] at hVhigh; exact_mod_cast hVhigh
        have hzRange : PhaseEvolution.inOperationRange s k d := by
          constructor
          · dsimp [W] at hWlow; exact_mod_cast hWlow
          · dsimp [W] at hWhigh; exact_mod_cast hWhigh
        apply hboth
        constructor
        · simp only [PhaseEvolution.rawGroupSupport, ite_eq_left hs, Set.mem_union]
          exact Or.inr ⟨j, c, hyRange, hyI⟩
        · simp only [PhaseEvolution.rawGroupSupport, ite_eq_left hs, Set.mem_union]
          exact Or.inr ⟨k, d, hzRange, hzI⟩
      have hWbase : (stageBoundary (s + 4) : ℝ) ≤ W :=
        (show (stageBoundary (s + 4) : ℝ) ≤ stageBoundary (s + 5) by
          exact_mod_cast stageBoundary_strictMono.monotone (show s + 4 ≤ s + 5 by omega)).trans hWlater
      have hxSmall : (x : ℝ) < boundaryWidth W := hxHighR.trans (hS s hsS W hWbase)
      have hwV : boundaryWidth V ≤ boundaryWidth W :=
        boundaryWidth_strictMonoOn.monotoneOn hVtail hWtail.1 hVWreal
      have hapR : (x : ℝ) + z = 2 * y := by exact_mod_cast hap
      have hyDist : |(y : ℝ) - V| ≤ boundaryWidth V := by
        simpa [V, PhaseEvolution.boundaryCenter] using hwidthY
      have hzDist : |(z : ℝ) - W| ≤ boundaryWidth W := by
        simpa [W, PhaseEvolution.boundaryCenter] using hwidthZ
      have hyBound := abs_le.mp hyDist
      have hzBound := abs_le.mp hzDist
      have hnearR : |W - 2 * V| ≤ (separationScale (evolutionExponent k) : ℝ) * W := by
        apply abs_le.mpr
        constructor <;> linarith
      have hnear : |PhaseEvolution.boundaryCenter k d - 2 * PhaseEvolution.boundaryCenter j c| ≤
          separationScale (evolutionExponent k) * PhaseEvolution.boundaryCenter k d := by
        dsimp [V, W] at hnearR
        exact_mod_cast hnearR
      have hjk := phase_exponent_le_of_le (evolution_phase_bounds j c hselectedY.1).1
        (evolution_phase_bounds k d hselectedZ.1).2
        (by simpa [PhaseEvolution.boundaryCenter, mul_comm] using hVW)
      have hc' := evolution_phases_monotone hjk hselectedY.1
      have hVrays : PhaseEvolution.boundaryCenter j c ∈ rays (evolution.phases k) := by
        refine ⟨c, hc', (j : ℤ), ?_⟩
        simp [PhaseEvolution.boundaryCenter, mul_comm]
      have hWrays : PhaseEvolution.boundaryCenter k d ∈ rays (evolution.phases k) := by
        refine ⟨d, hselectedZ.1, (k : ℤ), ?_⟩
        simp [PhaseEvolution.boundaryCenter, mul_comm]
      have hdouble := rays_near_double (evolution_dyadic k) hVrays hWrays hnear
      obtain ⟨t, ht, hyRange, hzRange⟩ :=
        doubled_selected_boundaries_change_range hselectedY hselectedZ hdouble
      have hgap1 := stageBoundary_gap (s + 3)
      have hgap2 := stageBoundary_gap (s + 4)
      rw [show s + 3 + 1 = s + 4 by omega] at hgap1
      rw [show s + 4 + 1 = s + 5 by omega] at hgap2
      have hgap256 : 256 * stageBoundary (s + 3) ≤ stageBoundary (s + 5) := by nlinarith
      have hgap256R : (256 : ℝ) * stageBoundary (s + 3) ≤ stageBoundary (s + 5) := by exact_mod_cast hgap256
      have hsmallPoint : 512 * (x : ℝ) < 5 * W := by linarith
      refine Or.inr (Or.inr ⟨t, ht, ?_, ?_, hCenterLt hdouble, ?_⟩)
      · simp only [PhaseEvolution.rawGroupSupport, ite_eq_left ht, Set.mem_ofPred_eq]
        exact ⟨j, c, hyRange, hyI⟩
      · simp only [PhaseEvolution.rawGroupSupport, ite_eq_left ht, Set.mem_ofPred_eq]
        exact ⟨k, d, hzRange, hzI⟩
      · exact change_support_after_small_point ht hselectedZ.1 hzRange hsmallPoint

end Erdos197Density.PhaseGrid

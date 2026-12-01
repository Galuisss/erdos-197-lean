import Erdos197Density.HeightGeometry

namespace Erdos197Density.PhaseGrid

/-- Old first terms cannot accompany an upper height transfer. -/
theorem eventually_no_height_upper :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ color : PrincipalColor,
      stageOperation s = some (.increaseHeight color) → ∀ x y z : ℕ,
      0 < x → x < y → x + z = 2 * y → x ≤ 2 * stageBoundary (s - 5) →
      y ∈ evolution.boundaryPoints ∪ evolution.heightPointsAt s →
      z ∈ evolution.boundaryPoints ∪ evolution.heightPointsAt s →
      (y ∈ evolution.heightPointsAt s ∨ z ∈ evolution.heightPointsAt s) → False := by
  obtain ⟨D₀, hfree⟩ := eventually_height_boundary_free
  obtain ⟨Q₀, hgap⟩ := eventually_no_other_physicalBoundary
  obtain ⟨R₀, hdouble⟩ := Filter.eventually_atTop.mp boundaryWidth_eventually_doubling_le_three
  apply Filter.eventually_atTop.mp
  filter_upwards [eventually_stageBoundary_sub_ge 4 D₀, eventually_stageBoundary_sub_ge 4 Q₀,
    eventually_stageBoundary_sub_ge 4 R₀, eventually_stageBoundary_sub_ge 4 (Real.exp 100),
    eventually_old_point_small_for_height] with s hD hQ hR hExp hOld
  intro color hs x y z hx hxy hap hxold hy hz hupper
  let B : ℝ := stageBoundary (s - 4)
  have hBpos : 0 < B := (Real.exp_pos 100).trans_le hExp
  have hBone : 1 ≤ B := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 100)).le.trans hExp
  have hsTransfer : PhaseEvolution.isTransferStage s := Or.inr ⟨color, hs⟩
  have hupperOp : y ∈ evolution.heightPointsAt s ∪ evolution.transitionPointsAt s ∨
      z ∈ evolution.heightPointsAt s ∪ evolution.transitionPointsAt s :=
    hupper.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))
  have hwindow := operation_upper_window hsTransfer hx hxy hap hupperOp
  have hlower := height_upper_lower hs hx hxy hap hupper
  have hyz : y < z := by omega
  have hapR : (x : ℝ) + z = 2 * y := by exact_mod_cast hap
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hxoldR : (x : ℝ) ≤ 2 * stageBoundary (s - 5) := by exact_mod_cast hxold
  have hold : ∀ v : ℝ, B ≤ v → (x : ℝ) < boundaryWidth v :=
    fun v hv => hxoldR.trans_lt (hOld v hv)
  have hMlow : (stageBoundary (s - 5) : ℝ) ≤ B := by
    have hnat := stageBoundary_strictMono.monotone (show s - 5 ≤ s - 4 by omega)
    dsimp [B]
    exact_mod_cast hnat
  have hMhigh : (stageBoundary (s + 4) : ℝ) ≤ stageBoundary (s + 5) := by
    exact_mod_cast stageBoundary_strictMono.monotone (show s + 4 ≤ s + 5 by omega)
  rcases hy with hyG | hyH <;> rcases hz with hzG | hzH
  · rcases hupper with hyH | hzH
    · exact hyH.1 hyG
    · exact hzH.1 hzG
  · obtain ⟨k, a, hselected, hwidth⟩ := hyG
    let Q : ℝ := PhaseEvolution.boundaryCenter k a
    have hyI : y ∈ evolution.boundaryInterval k a :=
      ⟨hselected, by simpa [PhaseEvolution.boundaryCenter] using hwidth⟩
    have hQlow := height_upper_center_lower hyI hlower.1
    change 4 * B ≤ Q at hQlow
    have hQbase : B ≤ Q := by linarith
    have hDbase : B ≤ 2 * Q := by linarith
    have hQphysical : evolution.physicalBoundary Q := by
      refine ⟨k, a, hselected.1, ?_⟩
      simp [Q, PhaseEvolution.boundaryCenter]
    have hrange := boundaryInterval_range_of_operation_window hsTransfer hyI hwindow.1.1 hwindow.1.2
    have hQnominal : evolution.nominalColorReal Q = color :=
      (evolution.nominalColorReal_boundaryCenter evolution_phase_bounds hselected.1).trans
        (selected_boundary_nominal_near_height hs hrange hselected)
    have hQlo : (stageBoundary (s - 5) : ℝ) ≤ Q := by
      dsimp [Q]
      exact_mod_cast hrange.1
    have hQhi : Q < (stageBoundary (s + 5) : ℝ) := by
      dsimp [Q]
      exact_mod_cast hrange.2
    have hDcolor := nominalColorReal_double_ne_near_height hs hQlo hQhi
    rw [hQnominal] at hDcolor
    have hw := boundaryWidth_strictMonoOn.monotoneOn (hExp.trans hQbase) (hExp.trans hDbase)
      (show Q ≤ 2 * Q by linarith)
    have hsmall := hold (2 * Q) hDbase
    have hwpos := boundaryWidth_pos (hBone.trans hDbase)
    have hyDist : |(y : ℝ) - Q| ≤ boundaryWidth Q := by
      simpa [Q, PhaseEvolution.boundaryCenter] using hwidth
    have hyBounds := abs_le.mp hyDist
    apply hfree s z color hs hzH (2 * Q) (double_physicalBoundary hQphysical)
      (hD.trans hDbase) hDcolor
    apply abs_le.mpr
    constructor <;> linarith
  · obtain ⟨k, a, hselected, hwidth⟩ := hzG
    let Q : ℝ := PhaseEvolution.boundaryCenter k a
    let D : ℝ := Q / 2
    have hzI : z ∈ evolution.boundaryInterval k a :=
      ⟨hselected, by simpa [PhaseEvolution.boundaryCenter] using hwidth⟩
    have hQlow := height_upper_center_lower hzI hlower.2
    change 4 * B ≤ Q at hQlow
    have hDbase : B ≤ D := by dsimp [D]; linarith
    have hrange := boundaryInterval_range_of_operation_window hsTransfer hzI hwindow.2.1 hwindow.2.2
    obtain ⟨j, hkj, haj, hjcolor, hhalf⟩ := previous_boundary_near_height hs hrange hselected
    have hDcenter : D = (PhaseEvolution.boundaryCenter j a : ℝ) := by
      dsimp [D, Q]
      exact_mod_cast hhalf.symm
    have hDphysical : evolution.physicalBoundary D := by
      rw [hDcenter]
      refine ⟨j, a, haj, ?_⟩
      simp [PhaseEvolution.boundaryCenter]
    have hDcolor : evolution.nominalColorReal D ≠ color := by
      rw [hDcenter, evolution.nominalColorReal_boundaryCenter evolution_phase_bounds haj]
      exact hjcolor
    have hw : boundaryWidth Q ≤ 3 * boundaryWidth D := by
      have h := hdouble D (hR.trans hDbase)
      simpa only [show 2 * D = Q by dsimp [D]; ring] using h
    have hsmall := hold D hDbase
    have hwpos := boundaryWidth_pos (hBone.trans hDbase)
    have hzDist : |(z : ℝ) - Q| ≤ boundaryWidth Q := by
      simpa [Q, PhaseEvolution.boundaryCenter] using hwidth
    have hzBounds := abs_le.mp hzDist
    have hDQ : 2 * D = Q := by dsimp [D]; ring
    apply hfree s y color hs hyH D hDphysical (hD.trans hDbase) hDcolor
    apply abs_le.mpr
    constructor <;> linarith
  · let v : ℝ := (z : ℝ) / 2
    have hzLower : 8 * B ≤ (z : ℝ) := by
      dsimp [B]
      exact_mod_cast hlower.2
    have hvbase : B ≤ v := by dsimp [v]; linarith
    have hvy : v < (y : ℝ) := by dsimp [v]; linarith
    have hyHigh : (y : ℝ) < stageBoundary (s + 4) := by exact_mod_cast hwindow.1.2
    have hvHigh : v < (stageBoundary (s + 5) : ℝ) := (hvy.trans hyHigh).trans_le hMhigh
    have hyNominal : evolution.nominalColorReal (y : ℝ) = color :=
      (evolution.nominalColorReal_natCast y).trans (evolution.heightPointsAt_nominal_color hs hyH)
    have hzNominal : evolution.nominalColorReal (z : ℝ) = color :=
      (evolution.nominalColorReal_natCast z).trans (evolution.heightPointsAt_nominal_color hs hzH)
    have hdoubleV := nominalColorReal_double_ne_near_height hs (hMlow.trans hvbase) hvHigh
    have hvz : 2 * v = (z : ℝ) := by dsimp [v]; ring
    rw [hvz, hzNominal] at hdoubleV
    have hvcolor : evolution.nominalColorReal v ≠ evolution.nominalColorReal (y : ℝ) := by
      rw [hyNominal]
      exact Ne.symm hdoubleV
    have hex : ∃ Q : ℝ, evolution.physicalBoundary Q ∧ v < Q ∧ Q ≤ y := by
      by_contra h
      apply hvcolor
      apply evolution.nominalColorReal_eq_of_no_boundary evolution_one_mem (hBone.trans hvbase) hvy.le
      intro Q hvQ hQy hQphysical
      exact h ⟨Q, hQphysical, hvQ, hQy⟩
    obtain ⟨Q, hQphysical, hvQ, hQy⟩ := hex
    have hQbase : B ≤ Q := hvbase.trans hvQ.le
    have hwQ := boundaryWidth_pos (hBone.trans hQbase)
    have hxQ := hold Q hQbase
    have hnoBoundary : ∀ R : ℝ, Q < R → R ≤ y → ¬ evolution.physicalBoundary R := by
      intro R hQR hRy hRphysical
      have hdist : |R - Q| ≤ 9 * boundaryWidth Q := by
        rw [abs_of_pos (sub_pos.mpr hQR)]
        dsimp [v] at hvQ
        linarith
      have heq := hgap Q R hQphysical hRphysical (hQ.trans hQbase) hdist
      exact (ne_of_gt hQR) heq
    have hQnominal : evolution.nominalColorReal Q = color :=
      (evolution.nominalColorReal_eq_of_no_boundary evolution_one_mem (hBone.trans hQbase) hQy
        hnoBoundary).trans hyNominal
    have hQhigh : Q < (stageBoundary (s + 5) : ℝ) := (hQy.trans_lt hyHigh).trans_le hMhigh
    have hDcolor := nominalColorReal_double_ne_near_height hs (hMlow.trans hQbase) hQhigh
    rw [hQnominal] at hDcolor
    have hDbase : B ≤ 2 * Q := by linarith
    have hxD := hold (2 * Q) hDbase
    have hwD := boundaryWidth_pos (hBone.trans hDbase)
    apply hfree s z color hs hzH (2 * Q) (double_physicalBoundary hQphysical)
      (hD.trans hDbase) hDcolor
    apply abs_le.mpr
    dsimp [v] at hvQ
    constructor <;> linarith

end Erdos197Density.PhaseGrid

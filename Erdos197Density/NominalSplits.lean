import Erdos197Density.NominalIntervals
import Erdos197Density.GridConstruction

namespace Erdos197Density.PhaseGrid

open Classical

theorem evolution_real_phase_count_succ (k : ℕ) (u : ℝ) (hk : splitAtLayer k) :
    ((evolution.phases (k + 1)).filter (fun a : ℚ => (a : ℝ) ≤ u)).card =
      ((evolution.phases k).filter (fun a : ℚ => (a : ℝ) ≤ u)).card +
        (if ((splitCuts (completedSplits k)).1 : ℝ) ≤ u then 1 else 0) +
        (if ((splitCuts (completedSplits k)).2 : ℝ) ≤ u then 1 else 0) := by
  have hnot := splitCuts_notMem (completedSplits k)
  have hcuts := splitCuts_lt (completedSplits k)
  have hnew1 : (splitCuts (completedSplits k)).1 ∉
      (evolution.phases k).filter (fun a : ℚ => (a : ℝ) ≤ u) :=
    fun h => hnot.1 (Finset.mem_filter.mp h).1
  have hnew2 : (splitCuts (completedSplits k)).2 ∉
      (evolution.phases k).filter (fun a : ℚ => (a : ℝ) ≤ u) :=
    fun h => hnot.2 (Finset.mem_filter.mp h).1
  have hnew2' : (splitCuts (completedSplits k)).2 ∉ insert (splitCuts (completedSplits k)).1
      ((evolution.phases k).filter (fun a : ℚ => (a : ℝ) ≤ u)) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨ne_of_gt hcuts, hnew2⟩
  rw [evolution_phases_succ, ite_eq_left hk]
  by_cases ha : ((splitCuts (completedSplits k)).1 : ℝ) ≤ u <;>
    by_cases hb : ((splitCuts (completedSplits k)).2 : ℝ) ≤ u <;>
    simp [Finset.filter_insert, ha, hb, hnew1, hnew2, hnew2',
      Finset.card_insert_of_notMem, Nat.add_assoc]

theorem color_parity_after_insert (k n delta : ℕ) (hn : 0 < n) (hdelta : delta ≤ 2) :
    ((if (k + 1 + (n + delta - 1)) % 2 = 0 then PrincipalColor.red else .blue) =
      (if (k + (n - 1)) % 2 = 0 then .red else .blue)) ↔ delta = 1 := by
  split_ifs with hnew hold
  all_goals simp_all
  all_goals omega

theorem evolution_nominalAtReal_succ_eq_iff (k : ℕ) {u : ℝ} (hu : 1 ≤ u) (hk : splitAtLayer k) :
    evolution.nominalAtReal (k + 1) u = evolution.nominalAtReal k u ↔
      ((splitCuts (completedSplits k)).1 : ℝ) ≤ u ∧ u < ((splitCuts (completedSplits k)).2 : ℝ) := by
  let n := ((evolution.phases k).filter (fun a : ℚ => (a : ℝ) ≤ u)).card
  have hn : 0 < n := Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr
    ⟨evolution_one_mem k, by simpa only [Rat.cast_one] using hu⟩⟩
  have hcount := evolution_real_phase_count_succ k u hk
  have hcuts : ((splitCuts (completedSplits k)).1 : ℝ) < (splitCuts (completedSplits k)).2 :=
    (Rat.cast_lt (K := ℝ)).mpr (splitCuts_lt (completedSplits k))
  unfold PhaseEvolution.nominalAtReal
  rw [hcount]
  have hparity := color_parity_after_insert k n
    ((if ((splitCuts (completedSplits k)).1 : ℝ) ≤ u then 1 else 0) +
      (if ((splitCuts (completedSplits k)).2 : ℝ) ≤ u then 1 else 0)) hn (by split_ifs <;> omega)
  have hassoc : n +
      (if ((splitCuts (completedSplits k)).1 : ℝ) ≤ u then 1 else 0) +
      (if ((splitCuts (completedSplits k)).2 : ℝ) ≤ u then 1 else 0) =
      n + ((if ((splitCuts (completedSplits k)).1 : ℝ) ≤ u then 1 else 0) +
        (if ((splitCuts (completedSplits k)).2 : ℝ) ≤ u then 1 else 0)) := by omega
  change _ ↔ _
  rw [hassoc]
  rw [hparity]
  by_cases ha : ((splitCuts (completedSplits k)).1 : ℝ) ≤ u <;>
    by_cases hb : ((splitCuts (completedSplits k)).2 : ℝ) ≤ u
  · simp [ha, hb, not_lt.mpr hb]
  · simp [ha, hb, lt_of_not_ge hb]
  · exfalso
    linarith
  · simp [ha, hb]

/-- Doubling preserves nominal color exactly inside the middle child being flipped. -/
theorem evolution_nominalColorReal_double_eq_iff {v : ℝ} (hv : 1 ≤ v) :
    evolution.nominalColorReal (2 * v) = evolution.nominalColorReal v ↔
      splitAtLayer (PhaseEvolution.realLayer v) ∧
      ((splitCuts (completedSplits (PhaseEvolution.realLayer v))).1 : ℝ) ≤
        v / (2 : ℝ) ^ PhaseEvolution.realLayer v ∧
      v / (2 : ℝ) ^ PhaseEvolution.realLayer v <
        ((splitCuts (completedSplits (PhaseEvolution.realLayer v))).2 : ℝ) := by
  have hphase : (2 * v) / (2 : ℝ) ^ (PhaseEvolution.realLayer v + 1) =
      v / (2 : ℝ) ^ PhaseEvolution.realLayer v := by rw [pow_succ]; field_simp
  by_cases hk : splitAtLayer (PhaseEvolution.realLayer v)
  · unfold PhaseEvolution.nominalColorReal
    rw [PhaseEvolution.realLayer_double hv, hphase]
    simpa only [hk, true_and] using evolution_nominalAtReal_succ_eq_iff _
      (PhaseEvolution.realPhase_bounds hv).1 hk
  · have hgrid : evolution.phases (PhaseEvolution.realLayer v + 1) =
        evolution.phases (PhaseEvolution.realLayer v) := by
      rw [evolution_phases_succ, ite_eq_right hk]
    have hne := evolution.nominalColorReal_double_ne_of_phases_eq hv hgrid
    simp only [hk, false_and, iff_false]
    exact hne

theorem evolution_double_same_in_middle {v : ℝ} (hv : 1 ≤ v)
    (hsame : evolution.nominalColorReal (2 * v) = evolution.nominalColorReal v) :
    splitAtLayer (PhaseEvolution.realLayer v) ∧ ∃ a b : ℚ,
      evolution.middleChild (PhaseEvolution.realLayer v) = some (a, b) ∧
      (a : ℝ) ≤ v / (2 : ℝ) ^ PhaseEvolution.realLayer v ∧
      v / (2 : ℝ) ^ PhaseEvolution.realLayer v < b := by
  obtain ⟨hk, hlo, hhi⟩ := evolution_nominalColorReal_double_eq_iff hv |>.mp hsame
  refine ⟨hk, (splitCuts (completedSplits (PhaseEvolution.realLayer v))).1,
    (splitCuts (completedSplits (PhaseEvolution.realLayer v))).2, ?_, hlo, hhi⟩
  simp only [evolution, ite_eq_left hk, Prod.mk.eta]

end Erdos197Density.PhaseGrid

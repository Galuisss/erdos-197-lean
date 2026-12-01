import Erdos197Density.GridLeaves

namespace Erdos197Density.PhaseGrid

namespace Cursor

theorem parentAt_notMem_prefix (C : Cursor) :
    (Mesh.sequence C.round).parentAt ⟨C.offset, C.bound⟩ ∉
      (Mesh.sequence C.round).parentPrefix C.offset := by
  let M := Mesh.sequence C.round
  let i : Fin (3 ^ C.round) := ⟨C.offset, C.bound⟩
  intro hmem
  have hstep := M.prefix_succ i
  have hc0 := M.prefix_card C.offset
  have hc1 := M.prefix_card (C.offset + 1)
  rw [Finset.insert_eq_of_mem hmem] at hstep
  have hcard := congrArg Finset.card hstep
  rw [hc0, hc1, min_eq_left C.bound.le, min_eq_left (Nat.succ_le_of_lt C.bound)] at hcard
  omega

/-- An old boundary lies outside both new cuts of the current parent. -/
theorem old_phase_outside_cuts (C : Cursor) {a : ℚ} (ha : a ∈ C.phases) :
    a < C.cuts.1 ∨ C.cuts.2 < a := by
  let M := Mesh.sequence C.round
  let q := M.parentAt ⟨C.offset, C.bound⟩
  have hq : q ∈ C.leaves := Finset.mem_union_left _
    (Finset.mem_sdiff.mpr ⟨M.parentAt_mem _, C.parentAt_notMem_prefix⟩)
  rw [← C.leaves_phases] at ha
  obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp ha
  have hpbound := M.partialLeaves_bounds (M.prefix_subset C.offset) p hp
  have hcuts := M.nextCuts_valid q (M.parentAt_mem _)
  by_cases hpq : p = q
  · left
    rw [← hpa, hpq]
    exact hcuts.1
  · have hsep := M.partialLeaves_separated (M.prefix_subset C.offset) hp hq hpq
    rcases hsep with hsep | hsep
    · left
      rw [← hpa]
      exact hpbound.2.1.trans_le hsep |>.trans hcuts.1
    · right
      rw [← hpa]
      exact hcuts.2.2.1.trans_le hsep

end Cursor

theorem splitPhases_filter_card (n : ℕ) {a : ℚ} (ha : a ∈ splitPhases n) :
    ((splitPhases (n + 1)).filter (· ≤ a)).card = ((splitPhases n).filter (· ≤ a)).card ∨
      ((splitPhases (n + 1)).filter (· ≤ a)).card = ((splitPhases n).filter (· ≤ a)).card + 2 := by
  classical
  have houtside := (Cursor.sequence n).old_phase_outside_cuts ha
  have hcuts := splitCuts_lt n
  have hnot := splitCuts_notMem n
  rw [splitPhases_succ]
  rcases houtside with hleft | hright
  · left
    have hleft' : a < (splitCuts n).1 := hleft
    have hright' : a < (splitCuts n).2 := hleft'.trans hcuts
    simp [Finset.filter_insert, not_le_of_gt hleft', not_le_of_gt hright']
  · right
    have hright' : (splitCuts n).2 < a := hright
    have hleft' : (splitCuts n).1 < a := hcuts.trans hright'
    rw [Finset.filter_insert, ite_eq_left hright'.le, Finset.filter_insert, ite_eq_left hleft'.le]
    have hnew1 : (splitCuts n).1 ∉ (splitPhases n).filter (· ≤ a) :=
      fun h => hnot.1 (Finset.mem_filter.mp h).1
    have hnew2 : (splitCuts n).2 ∉ insert (splitCuts n).1 ((splitPhases n).filter (· ≤ a)) := by
      simp only [Finset.mem_insert, Finset.mem_filter, not_or]
      exact ⟨ne_of_gt hcuts, fun h => hnot.2 h.1⟩
    rw [Finset.card_insert_of_notMem hnew2, Finset.card_insert_of_notMem hnew1]

theorem evolution_filter_card_succ (k : ℕ) {a : ℚ} (ha : a ∈ evolution.phases k) :
    ((evolution.phases (k + 1)).filter (· ≤ a)).card = ((evolution.phases k).filter (· ≤ a)).card ∨
      ((evolution.phases (k + 1)).filter (· ≤ a)).card = ((evolution.phases k).filter (· ≤ a)).card + 2 := by
  classical
  by_cases hsplit : splitAtLayer k
  · have h := splitPhases_filter_card (completedSplits k) ha
    rw [splitPhases_succ] at h
    rw [evolution_phases_succ, ite_eq_left hsplit]
    exact h
  · left
    rw [evolution_phases_succ, ite_eq_right hsplit]

/-- Every existing boundary changes nominal colour on entering the next layer. -/
theorem evolution_nominalAt_succ_ne (k : ℕ) {a : ℚ} (ha : a ∈ evolution.phases k) :
    evolution.nominalAt (k + 1) a ≠ evolution.nominalAt k a := by
  classical
  have hpositive : 0 < ((evolution.phases k).filter (· ≤ a)).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, le_rfl⟩⟩
  have hparity : (k + 1 + (((evolution.phases (k + 1)).filter (· ≤ a)).card - 1)) % 2 ≠
      (k + (((evolution.phases k).filter (· ≤ a)).card - 1)) % 2 := by
    rcases evolution_filter_card_succ k ha with hcard | hcard <;> rw [hcard] <;> omega
  have hmodold := Nat.mod_lt (k + (((evolution.phases k).filter (· ≤ a)).card - 1)) (by decide : 0 < 2)
  have hmodnew := Nat.mod_lt (k + 1 + (((evolution.phases (k + 1)).filter (· ≤ a)).card - 1))
    (by decide : 0 < 2)
  unfold PhaseEvolution.nominalAt PhaseEvolution.leafIndex
  split_ifs with hnew hold
  · exact False.elim (hparity (by omega))
  · simp
  · simp
  · exact False.elim (hparity (by omega))

end Erdos197Density.PhaseGrid

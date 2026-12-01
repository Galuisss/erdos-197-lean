import Erdos197Density.GridVariation

namespace Erdos197Density.PhaseGrid

theorem cuts_outer_margin {r : ℕ} {p cuts : Interval} (hc : CutsIn r p cuts) :
    (p.2 - p.1) / 4 ≤ cuts.1 - p.1 ∧ (p.2 - p.1) / 4 ≤ p.2 - cuts.2 := by
  have he := roundError_le r
  have ha := abs_le.mp hc.2.2.2.1
  have hb := abs_le.mp hc.2.2.2.2
  have hT : 0 < p.2 - p.1 := by linarith [hc.1, hc.2.1, hc.2.2.1]
  have hmul := mul_le_mul_of_nonneg_right he hT.le
  constructor <;> nlinarith

theorem childrenList_head_left (ps : List Interval) (cuts : Interval → Interval) :
    ((ps.flatMap (fun p => childrenList p (cuts p))).head?).map Prod.fst =
      ps.head?.map Prod.fst := by
  cases ps <;> simp [childrenList]

theorem childrenList_last_right (ps : List Interval) (cuts : Interval → Interval) :
    ((ps.flatMap (fun p => childrenList p (cuts p))).getLast?).map Prod.snd =
      ps.getLast?.map Prod.snd := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => simp [childrenList]
    | cons q ps =>
      simpa only [List.flatMap_cons, childrenList, List.cons_append, List.nil_append,
        List.getLast?_cons_cons] using ih

theorem orderedIntervals_head_left (r : ℕ) : (orderedIntervals r).head?.map Prod.fst = some 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simpa only [orderedIntervals, childrenList_head_left] using ih

theorem orderedIntervals_last_right (r : ℕ) : (orderedIntervals r).getLast?.map Prod.snd = some 2 := by
  induction r with
  | zero => rfl
  | succ r ih => simpa only [orderedIntervals, childrenList_last_right] using ih

theorem parentAt_eq_get (r : ℕ) (i : Fin (3 ^ r)) :
    (Mesh.sequence r).parentAt i = (orderedIntervals r)[i.val]'(by
      rw [orderedIntervals_length]
      exact i.isLt) := by
  let M := Mesh.sequence r
  have hmem : (orderedIntervals r)[i.val]'(by rw [orderedIntervals_length]; exact i.isLt) ∈ M.leaves := by
    rw [← orderedIntervals_toFinset]
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  apply left_endpoint_inj M.separated (fun p hp => (M.bounds p hp).2.1) (M.parentAt_mem i) hmem
  rw [M.parentAt_left]
  have hget := congrArg (fun xs : List ℚ => xs[i.val]?) (ordered_lefts_eq_sort r)
  rw [List.getElem?_eq_getElem (by rw [List.length_map, orderedIntervals_length]; exact i.isLt),
    List.getElem?_eq_getElem (by rw [Finset.length_sort, Mesh.card_phases]; exact i.isLt)] at hget
  have hval := Option.some.inj hget
  simpa only [List.getElem_map] using hval.symm

theorem first_parent_left (r : ℕ) :
    ((Mesh.sequence r).parentAt ⟨0, by positivity⟩).1 = 1 := by
  rw [parentAt_eq_get]
  have h := orderedIntervals_head_left r
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [orderedIntervals_length]; positivity),
    Option.map_some, Option.some.injEq] at h
  exact h

theorem last_parent_right (r : ℕ) :
    ((Mesh.sequence r).parentAt ⟨3 ^ r - 1, by exact Nat.sub_lt (by positivity) (by decide)⟩).2 = 2 := by
  rw [parentAt_eq_get]
  have h := orderedIntervals_last_right r
  rw [List.getLast?_eq_getElem?, orderedIntervals_length, List.getElem?_eq_getElem (by
      rw [orderedIntervals_length]; exact Nat.sub_lt (by positivity) (by decide)),
    Option.map_some, Option.some.injEq] at h
  exact h

theorem parentAt_left_strict (r : ℕ) (i j : Fin (3 ^ r)) (hij : i < j) :
    ((Mesh.sequence r).parentAt i).1 < ((Mesh.sequence r).parentAt j).1 := by
  rw [parentAt_eq_get, parentAt_eq_get]
  have h := List.pairwise_iff_getElem.mp (ordered_lefts_pairwise r) i.val j.val
    (by rw [List.length_map, orderedIntervals_length]; exact i.isLt)
    (by rw [List.length_map, orderedIntervals_length]; exact j.isLt) hij
  simpa only [List.getElem_map] using h

theorem first_parent_head (r : ℕ) :
    (orderedIntervals r).head? = some ((Mesh.sequence r).parentAt ⟨0, by positivity⟩) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [orderedIntervals_length]; positivity)]
  exact congrArg some (parentAt_eq_get r ⟨0, by positivity⟩).symm

theorem first_parent_next (r : ℕ) :
    (Mesh.sequence (r + 1)).parentAt ⟨0, by positivity⟩ =
      (((Mesh.sequence r).parentAt ⟨0, by positivity⟩).1,
        ((Mesh.sequence r).nextCuts ((Mesh.sequence r).parentAt ⟨0, by positivity⟩)).1) := by
  have hnext := first_parent_head (r + 1)
  change ((orderedIntervals r).flatMap (fun p => childrenList p ((Mesh.sequence r).nextCuts p))).head? = _ at hnext
  have hfirst := first_parent_head r
  cases hlist : orderedIntervals r with
  | nil =>
    rw [hlist] at hfirst
    simp only [List.head?_nil] at hfirst
    contradiction
  | cons p ps =>
    rw [hlist] at hfirst
    have hfirst' : (Mesh.sequence r).parentAt ⟨0, by positivity⟩ = p := (Option.some.inj hfirst).symm
    rw [hfirst']
    rw [hlist] at hnext
    simpa only [List.flatMap_cons, childrenList, List.cons_append, List.nil_append,
      List.head?_cons] using (Option.some.inj hnext).symm

namespace Cursor

theorem cuts_outer_bound (C : Cursor) :
    1 / (8 * (3 : ℚ) ^ C.round) ≤ C.cuts.1 - 1 ∧
      1 / (8 * (3 : ℚ) ^ C.round) ≤ 2 - C.cuts.2 := by
  let M := Mesh.sequence C.round
  let p := M.parentAt ⟨C.offset, C.bound⟩
  have hp := M.parentAt_mem ⟨C.offset, C.bound⟩
  have houter := cuts_outer_margin (M.nextCuts_valid p hp)
  have hlen := (Mesh.sequence_leaf_lengths C.round hp).1
  have hparent := M.bounds p hp
  have hfrac : 1 / (8 * (3 : ℚ) ^ C.round) = (1 / (2 * (3 : ℚ) ^ C.round)) / 4 := by ring
  change _ ≤ (M.nextCuts p).1 - 1 ∧ _ ≤ 2 - (M.nextCuts p).2
  rw [hfrac]
  constructor <;> linarith

theorem cuts_endpoint_separation (C : Cursor) :
    1 / (8 * (C.phases.card : ℚ)) ≤ C.cuts.1 - 1 ∧
      1 / (8 * (C.phases.card : ℚ)) ≤ 2 - C.cuts.2 := by
  have hcount : (3 : ℚ) ^ C.round ≤ C.phases.card := by
    have hc := C.phases_card
    exact_mod_cast (by omega : 3 ^ C.round ≤ C.phases.card)
  have hfrac : 1 / (8 * (C.phases.card : ℚ)) ≤ 1 / (8 * (3 : ℚ) ^ C.round) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact ⟨hfrac.trans C.cuts_outer_bound.1, hfrac.trans C.cuts_outer_bound.2⟩

theorem cuts_successive_round_bound (C : Cursor) :
    1 / (100 * (3 : ℚ) ^ C.round) ≤
      max (C.advance.cuts.1 - C.cuts.2) (C.cuts.1 - C.advance.cuts.2) := by
  let M := Mesh.sequence C.round
  let p := M.parentAt ⟨C.offset, C.bound⟩
  have hp := M.parentAt_mem ⟨C.offset, C.bound⟩
  have hpc := M.nextCuts_valid p hp
  have hpLen := Mesh.sequence_leaf_lengths C.round hp
  by_cases h : C.offset + 1 < 3 ^ C.round
  · let q := M.parentAt ⟨C.offset + 1, h⟩
    have hq := M.parentAt_mem ⟨C.offset + 1, h⟩
    have hqc := M.nextCuts_valid q hq
    have hqLen := Mesh.sequence_leaf_lengths C.round hq
    have hadv : C.advance.cuts = M.nextCuts q := by
      have he : C.advance = ⟨C.round, C.offset + 1, h⟩ := by simp [advance, h]
      rw [he]
      rfl
    have horder : p.1 < q.1 := parentAt_left_strict C.round _ _ (by change C.offset < C.offset + 1; omega)
    have hpq : p ≠ q := by intro he; rw [he] at horder; exact (lt_irrefl _ horder)
    have hsep : p.2 ≤ q.1 := by
      rcases M.separated hp hq hpq with hs | hs
      · exact hs
      · have hqpos := (M.bounds q hq).2.1
        linarith
    have hpo := cuts_outer_margin hpc
    have hqo := cuts_outer_margin hqc
    have hgap : 1 / (4 * (3 : ℚ) ^ C.round) ≤ (M.nextCuts q).1 - (M.nextCuts p).2 := by
      have hfrac : 1 / (4 * (3 : ℚ) ^ C.round) = (1 / (2 * (3 : ℚ) ^ C.round)) / 2 := by ring
      rw [hfrac]
      linarith
    have hsmall : 1 / (100 * (3 : ℚ) ^ C.round) ≤ 1 / (4 * (3 : ℚ) ^ C.round) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [show (0 : ℚ) ≤ 3 ^ C.round by positivity])
    rw [hadv]
    exact (hsmall.trans hgap).trans (le_max_left _ _)
  · let N := Mesh.sequence (C.round + 1)
    let q := N.parentAt ⟨0, by positivity⟩
    have hq := N.parentAt_mem ⟨0, by positivity⟩
    have hqc := N.nextCuts_valid q hq
    have hqLen := Mesh.sequence_leaf_lengths (C.round + 1) hq
    have hadv : C.advance.cuts = N.nextCuts q := by
      have he : C.advance = ⟨C.round + 1, 0, by positivity⟩ := by simp [advance, h]
      rw [he]
      rfl
    have hlast : C.offset = 3 ^ C.round - 1 := by have := C.bound; omega
    have hpRight : p.2 = 2 := by
      have hi : (⟨C.offset, C.bound⟩ : Fin (3 ^ C.round)) =
          ⟨3 ^ C.round - 1, by exact Nat.sub_lt (by positivity) (by decide)⟩ := Fin.ext hlast
      dsimp [p]
      rw [hi]
      exact last_parent_right C.round
    have hqLeft : q.1 = 1 := first_parent_left (C.round + 1)
    have hgap : 1 / (100 * (3 : ℚ) ^ C.round) ≤ (M.nextCuts p).1 - (N.nextCuts q).2 := by
      rcases Nat.eq_zero_or_pos C.round with hzero | hpos
      · have hoff : C.offset = 0 := by have := C.bound; rw [hzero] at this; norm_num at this; omega
        have hpfirst : p = M.parentAt ⟨0, by positivity⟩ := congrArg M.parentAt (Fin.ext hoff)
        have hqr : q.2 = (M.nextCuts p).1 := by
          have he := congrArg Prod.snd (first_parent_next C.round)
          change q.2 = (M.nextCuts (M.parentAt ⟨0, by positivity⟩)).1 at he
          rwa [← hpfirst] at he
        have hqo := (cuts_outer_margin hqc).2
        have hdenom : (1 / (2 * (3 : ℚ) ^ (C.round + 1))) = 1 / 6 := by rw [hzero]; norm_num
        have hqmin : (1 / 6 : ℚ) ≤ q.2 - q.1 := by
          rw [← hdenom]
          exact hqLen.1
        have hgoaldenom : (1 / (100 * (3 : ℚ) ^ C.round)) = 1 / 100 := by rw [hzero]; norm_num
        rw [hgoaldenom]
        rw [hqr] at hqo
        linarith
      · have hpow : (3 : ℚ) ≤ 3 ^ C.round := by
          simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3) hpos
        have hpow' : (9 : ℚ) ≤ 3 ^ (C.round + 1) := by rw [pow_succ]; nlinarith
        have hpUpper : 2 / (3 : ℚ) ^ C.round ≤ 2 / 3 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow
        have hqUpper : 2 / (3 : ℚ) ^ (C.round + 1) ≤ 2 / 9 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow'
        have hsmall : 1 / (100 * (3 : ℚ) ^ C.round) ≤ 1 / 100 :=
          one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        linarith [hpc.1, hqc.2.2.1, hpLen.2, hqLen.2]
    rw [hadv]
    exact hgap.trans (le_max_right _ _)

theorem cuts_successive_separation (C : Cursor) :
    1 / (100 * (C.phases.card : ℚ)) ≤
      max (C.advance.cuts.1 - C.cuts.2) (C.cuts.1 - C.advance.cuts.2) := by
  have hcount : (3 : ℚ) ^ C.round ≤ C.phases.card := by
    have hc := C.phases_card
    exact_mod_cast (by omega : 3 ^ C.round ≤ C.phases.card)
  have hfrac : 1 / (100 * (C.phases.card : ℚ)) ≤ 1 / (100 * (3 : ℚ) ^ C.round) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact hfrac.trans C.cuts_successive_round_bound

end Cursor

theorem splitCuts_endpoint_separation (n : ℕ) :
    1 / (8 * (2 * n + 1 : ℚ)) ≤ (splitCuts n).1 - 1 ∧
      1 / (8 * (2 * n + 1 : ℚ)) ≤ 2 - (splitCuts n).2 := by
  have h := (Cursor.sequence n).cuts_endpoint_separation
  change 1 / (8 * ((splitPhases n).card : ℚ)) ≤ (splitCuts n).1 - 1 ∧
    1 / (8 * ((splitPhases n).card : ℚ)) ≤ 2 - (splitCuts n).2 at h
  rw [splitPhases_card] at h
  exact_mod_cast h

theorem splitCuts_successive_separation (n : ℕ) :
    1 / (100 * (2 * n + 1 : ℚ)) ≤
      max ((splitCuts (n + 1)).1 - (splitCuts n).2)
        ((splitCuts n).1 - (splitCuts (n + 1)).2) := by
  have h := (Cursor.sequence n).cuts_successive_separation
  change 1 / (100 * ((splitPhases n).card : ℚ)) ≤
    max ((splitCuts (n + 1)).1 - (splitCuts n).2)
      ((splitCuts n).1 - (splitCuts (n + 1)).2) at h
  rw [splitPhases_card] at h
  exact_mod_cast h

theorem evolution_consecutive_splits_separated (k : ℕ) (hk : splitAtLayer k) :
    1 / (100 * (2 * completedSplits k + 1 : ℚ)) ≤
      max ((splitCuts (completedSplits (k + 1))).1 - (splitCuts (completedSplits k)).2)
        ((splitCuts (completedSplits k)).1 - (splitCuts (completedSplits (k + 1))).2) := by
  classical
  rw [completedSplits_succ, ite_eq_left hk]
  exact splitCuts_successive_separation (completedSplits k)

end Erdos197Density.PhaseGrid

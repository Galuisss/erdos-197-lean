import Erdos197Density.GridSeparation
import Erdos197Density.BoundaryGeometry
import Erdos197Density.StageScales
import Erdos197Density.Selection

namespace Erdos197Density
namespace PhaseGrid

namespace Cursor

theorem parent_not_processed (C : Cursor) :
    (Mesh.sequence C.round).parentAt ⟨C.offset, C.bound⟩ ∉
      (Mesh.sequence C.round).parentPrefix C.offset := by
  let M := Mesh.sequence C.round
  let i : Fin (3 ^ C.round) := ⟨C.offset, C.bound⟩
  intro hmem
  have hstep := M.prefix_succ i
  rw [Finset.insert_eq_of_mem hmem] at hstep
  have hc := congrArg Finset.card hstep
  simp only [Mesh.prefix_card] at hc
  change min (C.offset + 1) (3 ^ C.round) = min C.offset (3 ^ C.round) at hc
  have hb := C.bound
  rw [min_eq_left (by omega : C.offset + 1 ≤ 3 ^ C.round), min_eq_left hb.le] at hc
  omega

theorem parent_mem_leaves (C : Cursor) :
    (Mesh.sequence C.round).parentAt ⟨C.offset, C.bound⟩ ∈ C.leaves :=
  Finset.mem_union_left _ (Finset.mem_sdiff.mpr
    ⟨(Mesh.sequence C.round).parentAt_mem _, C.parent_not_processed⟩)

theorem old_phase_outside_parent (C : Cursor) {a : ℚ} (ha : a ∈ C.phases) :
    a ≤ ((Mesh.sequence C.round).parentAt ⟨C.offset, C.bound⟩).1 ∨
      ((Mesh.sequence C.round).parentAt ⟨C.offset, C.bound⟩).2 ≤ a := by
  let M := Mesh.sequence C.round
  let p := M.parentAt ⟨C.offset, C.bound⟩
  rw [← C.leaves_phases] at ha
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
  by_cases hpq : p = q
  · exact Or.inl (by rw [← hpq])
  · have hsep := M.partialLeaves_separated (M.prefix_subset C.offset)
    have hpos := (M.partialLeaves_bounds (M.prefix_subset C.offset) q hq).2.1
    rcases hsep C.parent_mem_leaves hq hpq with hs | hs
    · exact Or.inr hs
    · exact Or.inl (hpos.le.trans hs)

theorem old_phase_separation (C : Cursor) {a : ℚ} (ha : a ∈ C.phases) :
    1 / (8 * (C.phases.card : ℚ)) ≤ max (C.cuts.1 - a) (a - C.cuts.2) := by
  let M := Mesh.sequence C.round
  let p := M.parentAt ⟨C.offset, C.bound⟩
  have hp := M.parentAt_mem ⟨C.offset, C.bound⟩
  have houter := cuts_outer_margin (M.nextCuts_valid p hp)
  have hlen := (Mesh.sequence_leaf_lengths C.round hp).1
  have hcount : (3 : ℚ) ^ C.round ≤ C.phases.card := by
    have hc := C.phases_card
    exact_mod_cast (by omega : 3 ^ C.round ≤ C.phases.card)
  have hfrac : 1 / (8 * (C.phases.card : ℚ)) ≤ 1 / (8 * (3 : ℚ) ^ C.round) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hscale : 1 / (8 * (3 : ℚ) ^ C.round) = (1 / (2 * (3 : ℚ) ^ C.round)) / 4 := by ring
  rw [hscale] at hfrac
  rcases C.old_phase_outside_parent ha with ha | ha
  · apply le_trans _ (le_max_left _ _)
    change _ ≤ (M.nextCuts p).1 - a
    linarith
  · apply le_trans _ (le_max_right _ _)
    change _ ≤ a - (M.nextCuts p).2
    linarith

end Cursor

theorem splitCuts_old_phase_separation (n : ℕ) {a : ℚ} (ha : a ∈ splitPhases n) :
    1 / (8 * (2 * n + 1 : ℚ)) ≤ max ((splitCuts n).1 - a) (a - (splitCuts n).2) := by
  have h := (Cursor.sequence n).old_phase_separation ha
  change 1 / (8 * ((splitPhases n).card : ℚ)) ≤
    max ((splitCuts n).1 - a) (a - (splitCuts n).2) at h
  rw [splitPhases_card] at h
  exact_mod_cast h

theorem evolution_old_phase_separation (k : ℕ) {a : ℚ} (ha : a ∈ evolution.phases k) :
    1 / (8 * (2 * k + 1 : ℚ)) ≤
      max ((splitCuts (completedSplits k)).1 - a) (a - (splitCuts (completedSplits k)).2) := by
  have h := splitCuts_old_phase_separation (completedSplits k) ha
  have hc : (2 * completedSplits k + 1 : ℚ) ≤ 2 * k + 1 := by
    exact_mod_cast (by have := completedSplits_le k; omega : 2 * completedSplits k + 1 ≤ 2 * k + 1)
  have hpos : (0 : ℚ) < 8 * (2 * completedSplits k + 1) := by positivity
  exact (one_div_le_one_div_of_le hpos (by linarith)).trans h

/-- Local widths are small compared with every separation used in a split layer. -/
theorem eventually_width_small_for_split :
    ∀ᶠ k : ℕ in Filter.atTop,
      (10000 * (2 * k + 1 : ℝ)) * boundaryWidth ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k := by
  have hlarge := ((Filter.tendsto_pow_atTop (by decide : 99 ≠ 0)).comp
    ((Filter.tendsto_atTop_mono (fun k : ℕ => by linarith)
      tendsto_natCast_atTop_atTop) : Filter.Tendsto (fun k : ℕ => (k : ℝ) + 1)
        Filter.atTop Filter.atTop)).eventually_ge_atTop 30000
  filter_upwards [hlarge] with k hk
  rw [boundaryWidth_dyadic]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hlin : 10000 * (2 * k + 1 : ℝ) ≤ 30000 * (k + 1) := by linarith
  have hbudget : 10000 * (2 * k + 1 : ℝ) ≤ (1 + (k : ℝ)) ^ 100 := by
    calc
      _ ≤ 30000 * ((k : ℝ) + 1) := hlin
      _ ≤ (((k : ℝ) + 1) ^ 99) * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = (1 + (k : ℝ)) ^ 100 := by rw [← pow_succ]; congr 1; ring
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (1 + k) ^ 100)).mpr
  nlinarith

/-- Old points before the operation range fit inside one local boundary width. -/
theorem eventually_old_point_small_for_split :
    ∀ᶠ s : ℕ in Filter.atTop, ∀ v : ℝ, (stageBoundary (s - 1) : ℝ) ≤ v →
      2 * (stageBoundary (s - 5) : ℝ) < boundaryWidth v := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (stageBoundary_absorbed_by_width 2 (by norm_num))
  apply Filter.eventually_atTop.mpr
  refine ⟨N + 2, ?_⟩
  intro s hs v hv
  have hs2 : 2 ≤ s := by omega
  have h := hN (s - 2) (by omega) v (by simpa only [show s - 2 + 1 = s - 1 by omega] using hv)
  have hmono : (stageBoundary (s - 5) : ℝ) ≤ stageBoundary (s - 2) := by
    exact_mod_cast stageBoundary_strictMono.monotone (by omega : s - 5 ≤ s - 2)
  linarith

theorem evolution_transition_spec {s n : ℕ} (hn : n ∈ evolution.transitionPointsAt s) :
    ∃ k : ℕ, PhaseEvolution.layer n = k ∧ layerStage k = s ∧ splitAtLayer k ∧
      2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧
      (2 : ℝ) ^ k * ((splitCuts (completedSplits k)).1 : ℝ) - boundaryWidth ((2 : ℝ) ^ k) ≤ n ∧
      (n : ℝ) ≤ (2 : ℝ) ^ k * ((splitCuts (completedSplits k)).2 : ℝ) + boundaryWidth ((2 : ℝ) ^ k) := by
  classical
  obtain ⟨k, a, b, hs, hchild, hlo, hhi, hleft, hright⟩ := hn
  have hk : splitAtLayer k := by
    by_contra hk
    simp [evolution, hk] at hchild
  have hpair : splitCuts (completedSplits k) = (a, b) :=
    Option.some.inj (by simpa only [evolution, ite_eq_left hk] using hchild)
  refine ⟨k, Nat.log_eq_of_pow_le_of_lt_pow hlo hhi, hs, hk, hlo, hhi, ?_, ?_⟩
  · simpa only [hpair] using hleft
  · simpa only [hpair] using hright

theorem boundaryWidth_dyadic_add_le (k r : ℕ) :
    boundaryWidth ((2 : ℝ) ^ (k + r)) ≤ (2 : ℝ) ^ r * boundaryWidth ((2 : ℝ) ^ k) := by
  rw [boundaryWidth_dyadic, boundaryWidth_dyadic]
  have hden : (1 + (k : ℝ)) ^ 100 ≤ (1 + ((k + r : ℕ) : ℝ)) ^ 100 := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (by omega : 1 + k ≤ 1 + (k + r))
  calc
    (2 : ℝ) ^ (k + r) / (1 + ((k + r : ℕ) : ℝ)) ^ 100 ≤
        (2 : ℝ) ^ (k + r) / (1 + (k : ℝ)) ^ 100 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = (2 : ℝ) ^ r * ((2 : ℝ) ^ k / (1 + (k : ℝ)) ^ 100) := by rw [pow_add]; ring

theorem boundary_center_local_width (k : ℕ) (hlarge : 4 * Real.exp (100 : ℝ) ≤ (2 : ℝ) ^ k)
    {n l : ℕ} {a : ℚ} (hn : n ∈ evolution.boundaryInterval l a)
    (hlo : (2 : ℝ) ^ k / 2 ≤ n) (hhi : (n : ℝ) ≤ 4 * (2 : ℝ) ^ k) :
    (2 : ℝ) ^ k / 4 ≤ (PhaseEvolution.boundaryCenter l a : ℝ) ∧
      (PhaseEvolution.boundaryCenter l a : ℝ) ≤ 8 * (2 : ℝ) ^ k ∧
      boundaryWidth (PhaseEvolution.boundaryCenter l a) ≤ 8 * boundaryWidth ((2 : ℝ) ^ k) := by
  have hbound := (evolution.boundaryInterval_center_bounds evolution_phase_bounds hn).2
  have hclo : (2 : ℝ) ^ k / 4 ≤ (PhaseEvolution.boundaryCenter l a : ℝ) := by linarith
  have hctail : Real.exp (100 : ℝ) ≤ (PhaseEvolution.boundaryCenter l a : ℝ) := by linarith
  have hexp : (2 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
  have hc2 : (2 : ℝ) ≤ (PhaseEvolution.boundaryCenter l a : ℝ) := hexp.trans hctail
  have hcle := evolution.boundaryInterval_center_lower hn hc2
  have hchi : (PhaseEvolution.boundaryCenter l a : ℝ) ≤ 8 * (2 : ℝ) ^ k := by linarith
  have h8tail : Real.exp (100 : ℝ) ≤ 8 * (2 : ℝ) ^ k := by
    have hp : (0 : ℝ) ≤ 2 ^ k := by positivity
    linarith
  have hmono := boundaryWidth_strictMonoOn.monotoneOn hctail h8tail hchi
  have h8 : boundaryWidth (8 * (2 : ℝ) ^ k) ≤ 8 * boundaryWidth ((2 : ℝ) ^ k) := by
    simpa only [pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num, mul_comm] using boundaryWidth_dyadic_add_le k 3
  exact ⟨hclo, hchi, hmono.trans h8⟩

theorem scaled_gap_conflict {P W L g : ℝ} (hP : 0 < P) (hW : 0 < W) (hL : 0 < L)
    (hsmall : 10000 * L * W ≤ P) (hgap : 1 / (100 * L) ≤ g) (hclose : P * g ≤ 10 * W) : False := by
  have hgap' := (div_le_iff₀ (by positivity : 0 < 100 * L)).mp hgap
  have hm := mul_le_mul_of_nonneg_left hgap' hP.le
  have hc := mul_le_mul_of_nonneg_left hclose (by positivity : 0 ≤ 100 * L)
  have hLW := mul_pos hL hW
  nlinarith

theorem evolution_cut_endpoint_separation_neighbor (k l : ℕ) (hl : l ≤ k + 1) :
    1 / (100 * (2 * k + 1 : ℝ)) ≤ ((splitCuts (completedSplits l)).1 : ℝ) - 1 ∧
      1 / (100 * (2 * k + 1 : ℝ)) ≤ 2 - ((splitCuts (completedSplits l)).2 : ℝ) := by
  have h := splitCuts_endpoint_separation (completedSplits l)
  have hc : completedSplits l ≤ k + 1 := (completedSplits_le l).trans hl
  have hm : (8 * (2 * completedSplits l + 1) : ℝ) ≤ 100 * (2 * k + 1) := by
    exact_mod_cast (by omega : 8 * (2 * completedSplits l + 1) ≤ 100 * (2 * k + 1))
  have hp : (0 : ℝ) < 8 * (2 * completedSplits l + 1) := by positivity
  have hfrac := one_div_le_one_div_of_le hp hm
  have h1 := (Rat.cast_le (K := ℝ)).mpr h.1
  have h2 := (Rat.cast_le (K := ℝ)).mpr h.2
  push_cast at h1 h2
  exact ⟨hfrac.trans h1, hfrac.trans h2⟩

theorem evolution_old_phase_separation_neighbor (k l : ℕ) (hl : l ≤ k + 1)
    {a : ℚ} (ha : a ∈ evolution.phases l) :
    1 / (100 * (2 * k + 1 : ℝ)) ≤
      max (((splitCuts (completedSplits l)).1 : ℝ) - a) ((a : ℝ) - (splitCuts (completedSplits l)).2) := by
  have h := evolution_old_phase_separation l ha
  have hm : (8 * (2 * l + 1) : ℝ) ≤ 100 * (2 * k + 1) := by exact_mod_cast (by omega : 8 * (2 * l + 1) ≤ 100 * (2 * k + 1))
  have hfrac := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 8 * (2 * l + 1)) hm
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  exact hfrac.trans h' 

theorem evolution_successive_gap (k : ℕ) (hk : splitAtLayer k) :
    1 / (100 * (2 * k + 1 : ℝ)) ≤
      max (((splitCuts (completedSplits (k + 1))).1 : ℝ) - (splitCuts (completedSplits k)).2)
        (((splitCuts (completedSplits k)).1 : ℝ) - (splitCuts (completedSplits (k + 1))).2) := by
  have h := evolution_consecutive_splits_separated k hk
  have hm : (100 * (2 * completedSplits k + 1) : ℝ) ≤ 100 * (2 * k + 1) := by
    exact_mod_cast (by have := completedSplits_le k; omega : 100 * (2 * completedSplits k + 1) ≤ 100 * (2 * k + 1))
  have hfrac := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 100 * (2 * completedSplits k + 1)) hm
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  exact hfrac.trans h' 

theorem boundary_center_layer_of_bounds {k l : ℕ} {a : ℚ}
    (ha : a ∈ evolution.phases l)
    (hlo : (2 : ℝ) ^ k ≤ (PhaseEvolution.boundaryCenter l a : ℝ))
    (hhi : (PhaseEvolution.boundaryCenter l a : ℝ) < (2 : ℝ) ^ (k + 1)) : l = k := by
  have hphase := evolution_phase_bounds l a ha
  have haR : (1 : ℝ) ≤ a ∧ (a : ℝ) < 2 := by exact_mod_cast hphase
  have hClo : (2 : ℝ) ^ l ≤ (PhaseEvolution.boundaryCenter l a : ℝ) := by
    unfold PhaseEvolution.boundaryCenter
    push_cast
    nlinarith [show (0 : ℝ) < 2 ^ l by positivity]
  have hChi : (PhaseEvolution.boundaryCenter l a : ℝ) < (2 : ℝ) ^ (l + 1) := by
    unfold PhaseEvolution.boundaryCenter
    push_cast
    rw [pow_succ]
    nlinarith [show (0 : ℝ) < 2 ^ l by positivity]
  apply le_antisymm
  · by_contra h
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k + 1 ≤ l)
    linarith
  · by_contra h
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : l + 1 ≤ k)
    linarith

theorem no_consecutive_transition_upper (k x y z : ℕ) (hx0 : 0 < x) (hap : x + z = 2 * y)
    (hsmall : (10000 * (2 * k + 1 : ℝ)) * boundaryWidth ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k)
    (hx : (x : ℝ) ≤ boundaryWidth ((2 : ℝ) ^ k)) (hk : splitAtLayer k)
    (hylo : (2 : ℝ) ^ k * ((splitCuts (completedSplits k)).1 : ℝ) - boundaryWidth ((2 : ℝ) ^ k) ≤ y)
    (hyhi : (y : ℝ) ≤ (2 : ℝ) ^ k * ((splitCuts (completedSplits k)).2 : ℝ) + boundaryWidth ((2 : ℝ) ^ k))
    (hzlo : (2 : ℝ) ^ (k + 1) * ((splitCuts (completedSplits (k + 1))).1 : ℝ) - boundaryWidth ((2 : ℝ) ^ (k + 1)) ≤ z)
    (hzhi : (z : ℝ) ≤ (2 : ℝ) ^ (k + 1) * ((splitCuts (completedSplits (k + 1))).2 : ℝ) + boundaryWidth ((2 : ℝ) ^ (k + 1))) : False := by
  have hP : (0 : ℝ) < 2 ^ k := by positivity
  have hW : 0 < boundaryWidth ((2 : ℝ) ^ k) := boundaryWidth_pos (one_le_pow₀ (by norm_num))
  have hW2 := boundaryWidth_dyadic_add_le k 1
  norm_num at hW2
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx0
  have hapR : (x : ℝ) + z = 2 * y := by exact_mod_cast hap
  have hclose : (2 : ℝ) ^ k *
      max (((splitCuts (completedSplits (k + 1))).1 : ℝ) - (splitCuts (completedSplits k)).2)
        (((splitCuts (completedSplits k)).1 : ℝ) - (splitCuts (completedSplits (k + 1))).2) ≤
          10 * boundaryWidth ((2 : ℝ) ^ k) := by
    rw [pow_succ] at hzlo hzhi hW2
    rcases le_total
        (((splitCuts (completedSplits (k + 1))).1 : ℝ) - (splitCuts (completedSplits k)).2)
        (((splitCuts (completedSplits k)).1 : ℝ) - (splitCuts (completedSplits (k + 1))).2) with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      nlinarith
  exact scaled_gap_conflict hP hW (by positivity) hsmall (evolution_successive_gap k hk) hclose

theorem split_endpoint_width_margin (k l : ℕ) (hl : l ≤ k + 1)
    (hsmall : 10000 * (2 * k + 1 : ℝ) * boundaryWidth ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k) :
    100 * boundaryWidth ((2 : ℝ) ^ k) ≤
      (2 : ℝ) ^ k * (((splitCuts (completedSplits l)).1 : ℝ) - 1) ∧
    100 * boundaryWidth ((2 : ℝ) ^ k) ≤
      (2 : ℝ) ^ k * (2 - ((splitCuts (completedSplits l)).2 : ℝ)) := by
  have he := evolution_cut_endpoint_separation_neighbor k l hl
  have hbudget : 100 * boundaryWidth ((2 : ℝ) ^ k) ≤
      (2 : ℝ) ^ k * (1 / (100 * (2 * k + 1 : ℝ))) := by
    rw [mul_one_div]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 100 * (2 * k + 1))).mpr
    nlinarith
  exact ⟨hbudget.trans (mul_le_mul_of_nonneg_left he.1 (by positivity)),
    hbudget.trans (mul_le_mul_of_nonneg_left he.2 (by positivity))⟩

theorem selected_after_split_old {k : ℕ} {a : ℚ} (hk : splitAtLayer k)
    (ha : evolution.selectedBoundary (k + 1) a) : a ∈ evolution.phases k := by
  have hmem := ha.1
  rw [evolution_phases_succ, ite_eq_left hk] at hmem
  have hnew := evolution_split_birth_unselected k hk
  rcases Finset.mem_insert.mp hmem with he | hmem
  · subst a
    exact False.elim (hnew.2 ha)
  · rcases Finset.mem_insert.mp hmem with he | hmem
    · subst a
      exact False.elim (hnew.1 ha)
    · exact hmem

theorem no_transition_then_boundary (k x y z : ℕ) (hx0 : 0 < x) (hxy : x < y)
    (hap : x + z = 2 * y)
    (hlarge : 4 * Real.exp (100 : ℝ) ≤ (2 : ℝ) ^ k)
    (hsmall : 10000 * (2 * k + 1 : ℝ) * boundaryWidth ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k)
    (hx : (x : ℝ) ≤ boundaryWidth ((2 : ℝ) ^ k)) (hk : splitAtLayer k)
    (hyP : 2 ^ k ≤ y) (hy2P : y < 2 ^ (k + 1))
    (hylo : (2 : ℝ) ^ k * ((splitCuts (completedSplits k)).1 : ℝ) - boundaryWidth ((2 : ℝ) ^ k) ≤ y)
    (hyhi : (y : ℝ) ≤ (2 : ℝ) ^ k * ((splitCuts (completedSplits k)).2 : ℝ) + boundaryWidth ((2 : ℝ) ^ k))
    {l : ℕ} {a : ℚ} (hz : z ∈ evolution.boundaryInterval l a) : False := by
  let P : ℝ := 2 ^ k
  let W := boundaryWidth P
  let C : ℝ := PhaseEvolution.boundaryCenter l a
  have hP : 0 < P := by dsimp [P]; positivity
  have hW : 0 < W := boundaryWidth_pos (one_le_pow₀ (by norm_num))
  have hapR : (x : ℝ) + z = 2 * y := by exact_mod_cast hap
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx0
  have hzyR : (y : ℝ) < z := by exact_mod_cast (by omega : y < z)
  have hyPR : P ≤ (y : ℝ) := by
    change (2 : ℝ) ^ k ≤ y
    exact_mod_cast hyP
  have hy2PR : (y : ℝ) < 2 * P := by
    have hcast : (y : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hy2P
    simpa only [pow_succ, mul_comm] using hcast
  have hG := boundary_center_local_width k hlarge hz (by dsimp [P] at hyPR; linarith)
    (by change (z : ℝ) ≤ 4 * P; linarith)
  have hCclose : |(z : ℝ) - C| ≤ 8 * W := hz.2.trans hG.2.2
  have hCb := abs_le.mp hCclose
  have hmargin := split_endpoint_width_margin k k (by omega) hsmall
  have hClo : 2 * P ≤ C := by nlinarith [hmargin.1]
  have hChi : C < 4 * P := by nlinarith [hmargin.2]
  have hp2 : (2 : ℝ) ^ (k + 1) = 2 * P := by dsimp [P]; rw [pow_succ]; ring
  have hp4 : (2 : ℝ) ^ (k + 1 + 1) = 4 * P := by dsimp [P]; rw [pow_succ, pow_succ]; ring
  have hl : l = k + 1 := boundary_center_layer_of_bounds hz.1.1 (by rwa [hp2]) (by rwa [hp4])
  subst l
  have haold := selected_after_split_old hk hz.1
  have hCeq : C = 2 * P * (a : ℝ) := by
    dsimp [C, P, PhaseEvolution.boundaryCenter]
    push_cast
    rw [pow_succ]
    ring
  rw [hCeq] at hCb
  have hgap := evolution_old_phase_separation_neighbor k k (by omega) haold
  have hclose : P * max (((splitCuts (completedSplits k)).1 : ℝ) - a)
      ((a : ℝ) - (splitCuts (completedSplits k)).2) ≤ 10 * W := by
    rcases le_total (((splitCuts (completedSplits k)).1 : ℝ) - a)
      ((a : ℝ) - (splitCuts (completedSplits k)).2) with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      nlinarith
  exact scaled_gap_conflict hP hW (by positivity) hsmall hgap hclose

theorem no_boundary_then_transition (k x y z : ℕ) (hx0 : 0 < x) (hxy : x < y)
    (hap : x + z = 2 * y)
    (hlarge : 4 * Real.exp (100 : ℝ) ≤ (2 : ℝ) ^ k)
    (hsmall : 10000 * (2 * k + 1 : ℝ) * boundaryWidth ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k)
    (hx : (x : ℝ) ≤ boundaryWidth ((2 : ℝ) ^ k))
    (hzP : 2 ^ (k + 1) ≤ z) (hz2P : z < 2 ^ (k + 2))
    (hzlo : (2 : ℝ) ^ (k + 1) * ((splitCuts (completedSplits (k + 1))).1 : ℝ) - boundaryWidth ((2 : ℝ) ^ (k + 1)) ≤ z)
    (hzhi : (z : ℝ) ≤ (2 : ℝ) ^ (k + 1) * ((splitCuts (completedSplits (k + 1))).2 : ℝ) + boundaryWidth ((2 : ℝ) ^ (k + 1)))
    {l : ℕ} {a : ℚ} (hy : y ∈ evolution.boundaryInterval l a) : False := by
  let P : ℝ := 2 ^ k
  let W := boundaryWidth P
  let C : ℝ := PhaseEvolution.boundaryCenter l a
  have hP : 0 < P := by dsimp [P]; positivity
  have hW : 0 < W := boundaryWidth_pos (one_le_pow₀ (by norm_num))
  have hapR : (x : ℝ) + z = 2 * y := by exact_mod_cast hap
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx0
  have hzyR : (y : ℝ) < z := by exact_mod_cast (by omega : y < z)
  have hzPR : 2 * P ≤ (z : ℝ) := by
    have hcast : (2 : ℝ) ^ (k + 1) ≤ z := by exact_mod_cast hzP
    simpa only [pow_succ, mul_comm] using hcast
  have hz2PR : (z : ℝ) < 4 * P := by
    have hcast : (z : ℝ) < (2 : ℝ) ^ (k + 2) := by exact_mod_cast hz2P
    have hp4 : (2 : ℝ) ^ (k + 2) = 4 * P := by dsimp [P]; rw [show k + 2 = k + 1 + 1 by omega, pow_succ, pow_succ]; ring
    rwa [hp4] at hcast
  have hG := boundary_center_local_width k hlarge hy
    (by change P / 2 ≤ (y : ℝ); linarith) (by change (y : ℝ) ≤ 4 * P; linarith)
  have hCclose : |(y : ℝ) - C| ≤ 8 * W := hy.2.trans hG.2.2
  have hCb := abs_le.mp hCclose
  have hmargin := split_endpoint_width_margin k (k + 1) le_rfl hsmall
  have hW2 := boundaryWidth_dyadic_add_le k 1
  norm_num at hW2
  rw [pow_succ] at hzlo hzhi hW2
  have hClo : P ≤ C := by nlinarith [hmargin.1]
  have hChi : C < 2 * P := by nlinarith [hmargin.2]
  have hp2 : (2 : ℝ) ^ (k + 1) = 2 * P := by dsimp [P]; rw [pow_succ]; ring
  have hl : l = k := boundary_center_layer_of_bounds hy.1.1 hClo (by rwa [hp2])
  subst l
  have haold : a ∈ evolution.phases (k + 1) := evolution_phases_monotone (Nat.le_succ k) hy.1.1
  have hCeq : C = P * (a : ℝ) := by
    dsimp [C, P, PhaseEvolution.boundaryCenter]
    push_cast
    rfl
  rw [hCeq] at hCb
  have hgap := evolution_old_phase_separation_neighbor k (k + 1) le_rfl haold
  have hclose : P * max (((splitCuts (completedSplits (k + 1))).1 : ℝ) - a)
      ((a : ℝ) - (splitCuts (completedSplits (k + 1))).2) ≤ 10 * W := by
    rcases le_total (((splitCuts (completedSplits (k + 1))).1 : ℝ) - a)
      ((a : ℝ) - (splitCuts (completedSplits (k + 1))).2) with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      nlinarith
  exact scaled_gap_conflict hP hW (by positivity) hsmall hgap hclose

theorem transition_forces_next_layer (k x y z : ℕ) (hx0 : 0 < x) (hap : x + z = 2 * y)
    (hsmall : 10000 * (2 * k + 1 : ℝ) * boundaryWidth ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k)
    (hx : (x : ℝ) ≤ boundaryWidth ((2 : ℝ) ^ k))
    (hylo : (2 : ℝ) ^ k * ((splitCuts (completedSplits k)).1 : ℝ) - boundaryWidth ((2 : ℝ) ^ k) ≤ y)
    (hyhi : (y : ℝ) ≤ (2 : ℝ) ^ k * ((splitCuts (completedSplits k)).2 : ℝ) + boundaryWidth ((2 : ℝ) ^ k)) :
    PhaseEvolution.layer z = k + 1 := by
  have hmargin := split_endpoint_width_margin k k (by omega) hsmall
  have hW : 0 < boundaryWidth ((2 : ℝ) ^ k) := boundaryWidth_pos (one_le_pow₀ (by norm_num))
  have hapR : (x : ℝ) + z = 2 * y := by exact_mod_cast hap
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx0
  have hzlo : (2 : ℝ) ^ (k + 1) ≤ z := by rw [pow_succ]; nlinarith [hmargin.1]
  have hzhi : (z : ℝ) < (2 : ℝ) ^ ((k + 1) + 1) := by
    rw [pow_succ, pow_succ]
    nlinarith [hmargin.2]
  exact Nat.log_eq_of_pow_le_of_lt_pow (by exact_mod_cast hzlo) (by exact_mod_cast hzhi)

theorem transition_forces_previous_layer (k x y z : ℕ) (hx0 : 0 < x) (hap : x + z = 2 * y)
    (hsmall : 10000 * (2 * k + 1 : ℝ) * boundaryWidth ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k)
    (hx : (x : ℝ) ≤ boundaryWidth ((2 : ℝ) ^ k))
    (hzlo : (2 : ℝ) ^ (k + 1) * ((splitCuts (completedSplits (k + 1))).1 : ℝ) - boundaryWidth ((2 : ℝ) ^ (k + 1)) ≤ z)
    (hzhi : (z : ℝ) ≤ (2 : ℝ) ^ (k + 1) * ((splitCuts (completedSplits (k + 1))).2 : ℝ) + boundaryWidth ((2 : ℝ) ^ (k + 1))) :
    PhaseEvolution.layer y = k := by
  have hmargin := split_endpoint_width_margin k (k + 1) le_rfl hsmall
  have hW : 0 < boundaryWidth ((2 : ℝ) ^ k) := boundaryWidth_pos (one_le_pow₀ (by norm_num))
  have hW2 := boundaryWidth_dyadic_add_le k 1
  norm_num at hW2
  rw [pow_succ] at hzlo hzhi hW2
  have hapR : (x : ℝ) + z = 2 * y := by exact_mod_cast hap
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx0
  have hylo : (2 : ℝ) ^ k ≤ y := by nlinarith [hmargin.1]
  have hyhi : (y : ℝ) < (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; nlinarith [hmargin.2]
  exact Nat.log_eq_of_pow_le_of_lt_pow (by exact_mod_cast hylo) (by exact_mod_cast hyhi)

theorem no_transition_first_upper_at_layer (s k x y z : ℕ) (hx0 : 0 < x) (hxy : x < y)
    (hap : x + z = 2 * y)
    (hlarge : 4 * Real.exp (100 : ℝ) ≤ (2 : ℝ) ^ k)
    (hsmall : 10000 * (2 * k + 1 : ℝ) * boundaryWidth ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k)
    (hx : (x : ℝ) ≤ boundaryWidth ((2 : ℝ) ^ k))
    (hy : y ∈ evolution.transitionPointsAt s) (hyLayer : PhaseEvolution.layer y = k)
    (hz : z ∈ evolution.boundaryPoints ∪ evolution.transitionPointsAt s) : False := by
  obtain ⟨i, hi, hs, hk, hyP, hy2P, hylo, hyhi⟩ := evolution_transition_spec hy
  have hik : i = k := hi.symm.trans hyLayer
  rw [hik] at hs hk hyP hy2P hylo hyhi
  rcases hz with hz | hz
  · obtain ⟨l, a, hselected, hwidth⟩ := hz
    exact no_transition_then_boundary k x y z hx0 hxy hap hlarge hsmall hx hk hyP hy2P hylo hyhi
      ⟨hselected, by simpa [PhaseEvolution.boundaryCenter] using hwidth⟩
  · obtain ⟨l, hl, hs', hlSplit, hzP, hz2P, hzlo, hzhi⟩ := evolution_transition_spec hz
    have hnext := transition_forces_next_layer k x y z hx0 hap hsmall hx hylo hyhi
    have hleq : l = k + 1 := hl.symm.trans hnext
    rw [hleq] at hzlo hzhi
    exact no_consecutive_transition_upper k x y z hx0 hap hsmall hx hk hylo hyhi hzlo hzhi

theorem no_transition_second_upper_at_layer (s k x y z : ℕ) (hx0 : 0 < x) (hxy : x < y)
    (hap : x + z = 2 * y)
    (hlarge : 4 * Real.exp (100 : ℝ) ≤ (2 : ℝ) ^ k)
    (hsmall : 10000 * (2 * k + 1 : ℝ) * boundaryWidth ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k)
    (hx : (x : ℝ) ≤ boundaryWidth ((2 : ℝ) ^ k))
    (hy : y ∈ evolution.boundaryPoints ∪ evolution.transitionPointsAt s)
    (hz : z ∈ evolution.transitionPointsAt s) (hzLayer : PhaseEvolution.layer z = k + 1) : False := by
  obtain ⟨l, hl, hs, hk, hzP, hz2P, hzlo, hzhi⟩ := evolution_transition_spec hz
  have hlk : l = k + 1 := hl.symm.trans hzLayer
  rw [hlk] at hs hk hzP hz2P hzlo hzhi
  rcases hy with hy | hy
  · obtain ⟨l, a, hselected, hwidth⟩ := hy
    exact no_boundary_then_transition k x y z hx0 hxy hap hlarge hsmall hx hzP
      (by simpa only [Nat.add_assoc] using hz2P) hzlo hzhi
      ⟨hselected, by simpa [PhaseEvolution.boundaryCenter] using hwidth⟩
  · obtain ⟨i, hi, hs', hiSplit, hyP, hy2P, hylo, hyhi⟩ := evolution_transition_spec hy
    have hprev := transition_forces_previous_layer k x y z hx0 hap hsmall hx hzlo hzhi
    have hieq : i = k := hi.symm.trans hprev
    rw [hieq] at hiSplit hylo hyhi
    exact no_consecutive_transition_upper k x y z hx0 hap hsmall hx hiSplit hylo hyhi hzlo hzhi

theorem split_layer_base_lower {s t : ℕ} (hs : layerStage t = s) (hs2 : 2 ≤ s) :
    stageExponent (s - 1) ≤ t - 1 ∧ s ≤ t := by
  have hstart := layerStage_lower t
  rw [hs] at hstart
  have hlength := stageLength_ge (s - 1)
  have hexp : stageExponent s = stageExponent (s - 1) + stageLength (s - 1) := by
    conv_lhs => rw [← show s - 1 + 1 = s by omega]
    rfl
  have hself := stageExponent_strictMono.le_apply (x := s)
  constructor <;> omega

/-- A transition upper term excludes a much earlier first term in the exceptional order. -/
theorem eventually_no_transition_upper :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ x y z : ℕ,
      0 < x → x < y → x + z = 2 * y → x ≤ 2 * stageBoundary (s - 5) →
      y ∈ evolution.boundaryPoints ∪ evolution.transitionPointsAt s →
      z ∈ evolution.boundaryPoints ∪ evolution.transitionPointsAt s →
      (y ∈ evolution.transitionPointsAt s ∨ z ∈ evolution.transitionPointsAt s) → False := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp eventually_width_small_for_split
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp eventually_old_point_small_for_split
  let N := max K ⌈4 * Real.exp (100 : ℝ)⌉₊
  refine ⟨max S (N + 2), ?_⟩
  intro s hs x y z hx0 hxy hap hxold hy hz hupper
  have hsS : S ≤ s := (le_max_left _ _).trans hs
  have hsN : N + 2 ≤ s := (le_max_right _ _).trans hs
  have hs2 : 2 ≤ s := by omega
  have hcontrols : ∀ t : ℕ, layerStage t = s → ∀ k : ℕ, t - 1 ≤ k →
      4 * Real.exp (100 : ℝ) ≤ (2 : ℝ) ^ k ∧
      10000 * (2 * k + 1 : ℝ) * boundaryWidth ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k ∧
      (x : ℝ) ≤ boundaryWidth ((2 : ℝ) ^ k) := by
    intro t ht k htk
    have hbase := split_layer_base_lower ht hs2
    have hkN : N ≤ k := by omega
    have hkK : K ≤ k := (le_max_left _ _).trans hkN
    have hkceil : ⌈4 * Real.exp (100 : ℝ)⌉₊ ≤ k := (le_max_right _ _).trans hkN
    have hceil : 4 * Real.exp (100 : ℝ) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hkceil)
    have hpow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have hkbase : stageExponent (s - 1) ≤ k := hbase.1.trans htk
    have hM : (stageBoundary (s - 1) : ℝ) ≤ (2 : ℝ) ^ k := by
      have hnat := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hkbase
      exact_mod_cast hnat
    have hwidth := hS s hsS ((2 : ℝ) ^ k) hM
    have hxoldR : (x : ℝ) ≤ 2 * (stageBoundary (s - 5) : ℝ) := by exact_mod_cast hxold
    exact ⟨hceil.trans hpow, hK k hkK, hxoldR.trans hwidth.le⟩
  rcases hupper with hyT | hzT
  · obtain ⟨k, hkLayer, hkStage, hkSplit, hyP, hy2P, hylo, hyhi⟩ := evolution_transition_spec hyT
    have hC := hcontrols k hkStage k (Nat.sub_le _ _)
    exact no_transition_first_upper_at_layer s k x y z hx0 hxy hap hC.1 hC.2.1 hC.2.2 hyT hkLayer hz
  · obtain ⟨t, htLayer, htStage, htSplit, hzP, hz2P, hzlo, hzhi⟩ := evolution_transition_spec hzT
    have hbase := split_layer_base_lower htStage hs2
    have ht1 : t - 1 + 1 = t := by omega
    have hC := hcontrols t htStage (t - 1) le_rfl
    exact no_transition_second_upper_at_layer s (t - 1) x y z hx0 hxy hap hC.1 hC.2.1 hC.2.2
      hy hzT (by simpa only [ht1] using htLayer)

end PhaseGrid
end Erdos197Density

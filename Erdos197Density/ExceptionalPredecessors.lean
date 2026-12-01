import Erdos197Density.ExceptionalBasic

namespace Erdos197Density
namespace PhaseEvolution

private theorem stageBoundary_ge_self (s : ℕ) : s ≤ stageBoundary s := by
  exact stageExponent_strictMono.le_apply.trans (Nat.lt_two_pow_self (n := stageExponent s)).le

theorem transferStage_ge (s : ℕ) (hs : isTransferStage s) : 20 ≤ s := by
  rcases hs with hs | ⟨color, hs⟩ <;>
    unfold stageOperation at hs <;> split_ifs at hs <;> simp_all <;> omega

private theorem changeStage_ge (s : ℕ) (hs : stageOperation s = some .changeSelections) : 40 ≤ s := by
  unfold stageOperation at hs
  split_ifs at hs <;> simp_all
  omega

theorem boundaryInterval_center_bounds (F : PhaseEvolution)
    (hphase : ∀ k a, a ∈ F.phases k → (1 : ℚ) ≤ a ∧ a < 2)
    {k n : ℕ} {a : ℚ} (hn : n ∈ F.boundaryInterval k a) :
    (1 : ℝ) ≤ boundaryCenter k a ∧ (n : ℝ) ≤ 2 * (boundaryCenter k a : ℝ) := by
  have ha := hphase k a hn.1.1
  have hpow : (1 : ℚ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hq : (1 : ℚ) ≤ boundaryCenter k a := by
    unfold boundaryCenter
    nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr ha.1)]
  have hc : (1 : ℝ) ≤ boundaryCenter k a := by exact_mod_cast hq
  have hw := boundaryWidth_le_self hc
  have hupper := (le_abs_self ((n : ℝ) - boundaryCenter k a)).trans hn.2
  exact ⟨hc, by linarith⟩

theorem boundaryInterval_center_lower (F : PhaseEvolution)
    {k n : ℕ} {a : ℚ} (hn : n ∈ F.boundaryInterval k a)
    (hc : (2 : ℝ) ≤ boundaryCenter k a) :
    (boundaryCenter k a : ℝ) ≤ 2 * n := by
  have hw := boundaryWidth_le_half hc
  have hbound := (abs_le.mp hn.2).1
  linarith

private theorem operation_stage_bound (F : PhaseEvolution)
    {s n : ℕ} (hn : n ∈ F.rawGroupSupport (.operation s)) : s ≤ 2 * n + 5 := by
  classical
  by_cases hs : isTransferStage s
  · have hs20 := transferStage_ge s hs
    simp only [rawGroupSupport, ite_eq_left hs, Set.mem_union] at hn
    rcases hn with (hn | hn) | ⟨k, a, hrange, hn⟩
    · obtain ⟨_, color, _, hstage, _⟩ := hn
      have hn0 : n ≠ 0 := by
        intro hz
        simp [hz, layer, layerStage_zero] at hstage
        omega
      have hlow := point_stage_lower hn0 hstage
      have hself := stageBoundary_ge_self (s - 3)
      omega
    · obtain ⟨k, a, b, hstage, _, hlo, _⟩ := hn
      have hk := layerStage_lower k
      rw [hstage] at hk
      have hbound := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      have hself := stageBoundary_ge_self s
      change s ≤ 2 ^ stageExponent s at hself
      omega
    · have hself := stageBoundary_ge_self (s - 5)
      have hrangeR : (stageBoundary (s - 5) : ℝ) ≤ boundaryCenter k a := by
        exact_mod_cast hrange.1
      have hc : (2 : ℝ) ≤ boundaryCenter k a := by
        have hselfR : (s - 5 : ℕ) ≤ (stageBoundary (s - 5) : ℝ) := by exact_mod_cast hself
        have hstageR : (15 : ℝ) ≤ (s - 5 : ℕ) := by exact_mod_cast (by omega : 15 ≤ s - 5)
        linarith
      have hbound := F.boundaryInterval_center_lower hn hc
      have hsR : (s - 5 : ℕ) ≤ (2 * n : ℝ) := by
        have hselfR : (s - 5 : ℕ) ≤ (stageBoundary (s - 5) : ℝ) := by exact_mod_cast hself
        linarith
      have hsN : s - 5 ≤ 2 * n := by exact_mod_cast hsR
      omega
  · simp [rawGroupSupport, hs] at hn

private theorem change_stage_bound (F : PhaseEvolution)
    (hphase : ∀ k a, a ∈ F.phases k → (1 : ℚ) ≤ a ∧ a < 2)
    {s n : ℕ} (hn : n ∈ F.rawGroupSupport (.change s)) : s ≤ 2 * n + 5 := by
  classical
  by_cases hs : stageOperation s = some .changeSelections
  · have hs40 := changeStage_ge s hs
    simp only [rawGroupSupport, ite_eq_left hs, Set.mem_ofPred_eq] at hn
    obtain ⟨k, a, hrange, hn⟩ := hn
    have hstage := stageExponent_strictMono.le_apply (x := s)
    change s ≤ stageExponent s at hstage
    have hrange_lower := hrange.1
    have hk : s - 2 ≤ k := by omega
    have ha := hphase k a hn.1.1
    have hcenter : (k : ℝ) ≤ boundaryCenter k a := by
      have hpow := (Nat.lt_two_pow_self (n := k)).le
      have hpowR : (k : ℚ) ≤ (2 : ℚ) ^ k := by exact_mod_cast hpow
      have hq : (k : ℚ) ≤ boundaryCenter k a := by
        unfold boundaryCenter
        nlinarith [show (0 : ℚ) < 2 ^ k by positivity]
      exact_mod_cast hq
    have hc : (2 : ℝ) ≤ boundaryCenter k a := by
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      linarith
    have hbound := F.boundaryInterval_center_lower hn hc
    have hkR : (s - 2 : ℕ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsR : (s - 2 : ℕ) ≤ (2 * n : ℝ) := by linarith
    have hsN : s - 2 ≤ 2 * n := by exact_mod_cast hsR
    omega
  · simp [rawGroupSupport, hs] at hn

private theorem single_group_bound (F : PhaseEvolution)
    (hphase : ∀ k a, a ∈ F.phases k → (1 : ℚ) ≤ a ∧ a < 2)
    {k n m : ℕ} {a : ℚ}
    (hn : n ∈ F.rawGroupSupport (.boundary k a))
    (hm : m ∈ F.rawGroupSupport (.boundary k a)) (hm4 : 4 ≤ m) : n ≤ 4 * m := by
  classical
  by_cases hreserved : reservedBoundary k a
  · simp [rawGroupSupport, hreserved] at hn
  · simp only [rawGroupSupport, ite_eq_right hreserved] at hn hm
    have hnbound := (F.boundaryInterval_center_bounds hphase hn).2
    have hmbound := (F.boundaryInterval_center_bounds hphase hm).2
    have hm4R : (4 : ℝ) ≤ m := by exact_mod_cast hm4
    have hc : (2 : ℝ) ≤ boundaryCenter k a := by linarith
    have hcenter := F.boundaryInterval_center_lower hm hc
    exact_mod_cast (by linarith : (n : ℝ) ≤ 4 * m)

/-- Every bounded initial collection of groups contains finitely many points. -/
theorem exceptionalGroupIndex_finite (F : PhaseEvolution)
    (hphase : ∀ k a, a ∈ F.phases k → (1 : ℚ) ≤ a ∧ a < 2)
    (hsplit : ∀ k a b, F.middleChild k = some (a, b) →
      stageOperation (layerStage k) = some .split)
    (tailIndex : ℕ) (htail : 4 ≤ stageBoundary tailIndex) (M : ℕ) :
    {n ∈ F.transferred ∩ Set.Ici (stageBoundary tailIndex) |
      F.exceptionalGroupIndex tailIndex n ≤ M}.Finite := by
  classical
  let operations : Set ℕ := ⋃ s ∈ Set.Iic (2 * M + 5), F.rawGroupSupport (.operation s)
  let changes : Set ℕ := ⋃ s ∈ Set.Iic (2 * M + 5), F.rawGroupSupport (.change s)
  have hopfinite : operations.Finite :=
    (Set.finite_Iic _).biUnion fun s _ => F.rawGroupSupport_finite hphase (.operation s)
  have hchangefinite : changes.Finite :=
    (Set.finite_Iic _).biUnion fun s _ => F.rawGroupSupport_finite hphase (.change s)
  apply ((hopfinite.union hchangefinite).union (Set.finite_Iic (4 * M))).subset
  rintro n ⟨⟨hn, hntail⟩, hindex⟩
  let label := F.elementGroup tailIndex n
  let m := F.groupMinimum tailIndex label
  have hnlabel : n ∈ F.groupSupport tailIndex label := F.elementGroup_spec tailIndex hsplit hn hntail
  have hmlabel : m ∈ F.groupSupport tailIndex label := F.groupMinimum_mem tailIndex label ⟨n, hnlabel⟩
  have hmM : m ≤ M := hindex
  cases hlabel : label with
  | operation s =>
    have hs := F.operation_stage_bound (by simpa [hlabel] using hmlabel.1)
    have hsM : s ≤ 2 * M + 5 := by omega
    exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr
      ⟨hsM, by simpa [hlabel] using hnlabel.1⟩⟩))
  | change s =>
    have hs := F.change_stage_bound hphase (by simpa [hlabel] using hmlabel.1)
    have hsM : s ≤ 2 * M + 5 := by omega
    exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr
      ⟨hsM, by simpa [hlabel] using hnlabel.1⟩⟩))
  | boundary k a =>
    have hm4 : 4 ≤ m := htail.trans hmlabel.2
    have hbound := F.single_group_bound hphase (by simpa [hlabel] using hnlabel.1)
      (by simpa [hlabel] using hmlabel.1) hm4
    exact Or.inr (hbound.trans (Nat.mul_le_mul_left 4 hmM))

theorem exceptionalKey_finite_predecessors (F : PhaseEvolution)
    (hphase : ∀ k a, a ∈ F.phases k → (1 : ℚ) ≤ a ∧ a < 2)
    (hsplit : ∀ k a b, F.middleChild k = some (a, b) →
      stageOperation (layerStage k) = some .split)
    (tailIndex : ℕ) (htail : 4 ≤ stageBoundary tailIndex) (x : ℕ) :
    (keyPredecessors (F.exceptional tailIndex) (F.exceptionalKey tailIndex) x).Finite := by
  let M := F.exceptionalGroupIndex tailIndex (liftedPoint tailIndex x)
  have hfinite := F.exceptionalGroupIndex_finite hphase hsplit tailIndex htail M
  apply (hfinite.preimage (liftedPoint_injective tailIndex).injOn).subset
  rintro n ⟨hn, hkey⟩
  have hlogkey := Prod.Lex.lt_iff.mp hkey
  have hindex : F.exceptionalGroupIndex tailIndex (liftedPoint tailIndex n) ≤ M :=
    hlogkey.elim (fun h => h.le) (fun h => h.1.le)
  refine ⟨⟨hn.2, ?_⟩, hindex⟩
  have hpos : 1 ≤ stageBoundary tailIndex := Nat.one_le_two_pow
  unfold liftedPoint
  have hn1 := hn.1
  change stageBoundary tailIndex ≤ n + stageBoundary tailIndex - 1
  omega

end PhaseEvolution

namespace PhaseGrid

theorem evolution_exceptionalKey_finite_predecessors (tailIndex : ℕ)
    (htail : 4 ≤ stageBoundary tailIndex) (x : ℕ) :
    (keyPredecessors (evolution.exceptional tailIndex) (evolution.exceptionalKey tailIndex) x).Finite :=
  evolution.exceptionalKey_finite_predecessors evolution_phase_bounds evolution_child_stage tailIndex htail x

end PhaseGrid
end Erdos197Density

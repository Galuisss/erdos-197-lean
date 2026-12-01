import Erdos197Density.ExceptionalGroups
import Erdos197Density.HeightGrowth
import Erdos197Density.Width
import Erdos197Density.GridConstruction

namespace Erdos197Density
namespace PhaseEvolution

theorem heightPointsAt_subset (F : PhaseEvolution) (s : ℕ) :
    F.heightPointsAt s ⊆ F.heightPoints := by
  rintro n ⟨hG, color, hs, hstage, hstage', hcolor, haddress, hright⟩
  exact ⟨hG, s, color, hs, hstage, hstage', hcolor, haddress, hright⟩

theorem heightPointsAt_empty_at_split (F : PhaseEvolution) {s : ℕ}
    (hs : stageOperation s = some .split) : F.heightPointsAt s = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro n ⟨_, color, hheight, _⟩
  rw [hs] at hheight
  cases hheight

theorem transitionPointsAt_subset (F : PhaseEvolution) (s : ℕ) :
    F.transitionPointsAt s ⊆ F.transitionPoints := by
  rintro n ⟨k, a, b, _, hchild, hlo, hhi, hleft, hright⟩
  exact ⟨k, a, b, hchild, hlo, hhi, hleft, hright⟩

theorem boundaryInterval_subset (F : PhaseEvolution) (k : ℕ) (a : ℚ) :
    F.boundaryInterval k a ⊆ F.boundaryPoints := by
  rintro n ⟨hselected, hwidth⟩
  exact ⟨k, a, hselected, by simpa [boundaryCenter] using hwidth⟩

theorem boundaryInterval_has_group (F : PhaseEvolution) (k : ℕ) (a : ℚ) :
    ∃ label : GroupLabel, F.boundaryInterval k a ⊆ F.rawGroupSupport label := by
  classical
  by_cases hreserved : reservedBoundary k a
  · rcases hreserved with ⟨s, hs, hrange⟩ | ⟨s, hs, hrange⟩
    · refine ⟨.operation s, ?_⟩
      intro n hn
      simp only [rawGroupSupport, ite_eq_left hs, Set.mem_union]
      exact Or.inr ⟨k, a, hrange, hn⟩
    · refine ⟨.change s, ?_⟩
      intro n hn
      simp only [rawGroupSupport, ite_eq_left hs, Set.mem_ofPred_eq]
      exact ⟨k, a, hrange, hn⟩
  · refine ⟨.boundary k a, ?_⟩
    simpa only [rawGroupSupport, ite_eq_right hreserved] using
      (Set.Subset.rfl : F.boundaryInterval k a ⊆ F.boundaryInterval k a)

theorem rawGroupSupport_subset (F : PhaseEvolution) (label : GroupLabel) :
    F.rawGroupSupport label ⊆ F.transferred := by
  intro n hn
  cases label with
  | operation s =>
    by_cases hs : isTransferStage s
    · simp only [rawGroupSupport, ite_eq_left hs, Set.mem_union] at hn
      rcases hn with (h | h) | ⟨k, a, _, h⟩
      · exact Or.inr (F.heightPointsAt_subset s h)
      · exact Or.inl (Or.inr (F.transitionPointsAt_subset s h))
      · exact Or.inl (Or.inl (F.boundaryInterval_subset k a h))
    · simp [rawGroupSupport, hs] at hn
  | change s =>
    by_cases hs : stageOperation s = some .changeSelections
    · simp only [rawGroupSupport, ite_eq_left hs, Set.mem_ofPred_eq] at hn
      obtain ⟨k, a, _, h⟩ := hn
      exact Or.inl (Or.inl (F.boundaryInterval_subset k a h))
    · simp [rawGroupSupport, hs] at hn
  | boundary k a =>
    by_cases hs : reservedBoundary k a
    · simp [rawGroupSupport, hs] at hn
    · exact Or.inl (Or.inl (F.boundaryInterval_subset k a (by
        simpa [rawGroupSupport, hs] using hn)))

theorem transferred_has_group (F : PhaseEvolution)
    (hsplit : ∀ k a b, F.middleChild k = some (a, b) →
      stageOperation (layerStage k) = some .split)
    {n : ℕ} (hn : n ∈ F.transferred) : ∃ label, n ∈ F.rawGroupSupport label := by
  classical
  rcases hn with (⟨k, a, hselected, hwidth⟩ | hn) | hn
  · have hinterval : n ∈ F.boundaryInterval k a :=
      ⟨hselected, by simpa [boundaryCenter] using hwidth⟩
    by_cases hreserved : reservedBoundary k a
    · rcases hreserved with ⟨s, hs, hrange⟩ | ⟨s, hs, hrange⟩
      · refine ⟨.operation s, ?_⟩
        simp only [rawGroupSupport, ite_eq_left hs, Set.mem_union]
        exact Or.inr ⟨k, a, hrange, hinterval⟩
      · refine ⟨.change s, ?_⟩
        simp only [rawGroupSupport, ite_eq_left hs, Set.mem_ofPred_eq]
        exact ⟨k, a, hrange, hinterval⟩
    · exact ⟨.boundary k a, by simpa [rawGroupSupport, hreserved] using hinterval⟩
  · obtain ⟨k, a, b, hchild, hlo, hhi, hleft, hright⟩ := hn
    have hs : isTransferStage (layerStage k) := Or.inl (hsplit k a b hchild)
    refine ⟨.operation (layerStage k), ?_⟩
    simp only [rawGroupSupport, ite_eq_left hs, Set.mem_union]
    exact Or.inl (Or.inr ⟨k, a, b, rfl, hchild, hlo, hhi, hleft, hright⟩)
  · obtain ⟨hG, s, color, hs, hlo, hhi, hc, ha, hright⟩ := hn
    have htransfer : isTransferStage s := Or.inr ⟨color, hs⟩
    refine ⟨.operation s, ?_⟩
    simp only [rawGroupSupport, ite_eq_left htransfer, Set.mem_union]
    exact Or.inl (Or.inl ⟨hG, color, hs, hlo, hhi, hc, ha, hright⟩)

theorem groupSupport_cover (F : PhaseEvolution) (tailIndex : ℕ)
    (hsplit : ∀ k a b, F.middleChild k = some (a, b) →
      stageOperation (layerStage k) = some .split) :
    (⋃ label, F.groupSupport tailIndex label) = F.transferred ∩ Set.Ici (stageBoundary tailIndex) := by
  ext n
  constructor
  · intro hn
    obtain ⟨label, hn⟩ := Set.mem_iUnion.mp hn
    exact ⟨F.rawGroupSupport_subset label hn.1, hn.2⟩
  · rintro ⟨htransferred, htail⟩
    obtain ⟨label, hlabel⟩ := F.transferred_has_group hsplit htransferred
    exact Set.mem_iUnion.mpr ⟨label, hlabel, htail⟩

theorem point_lt_stageBoundary {n s : ℕ} (hstage : layerStage (layer n) ≤ s) :
    n < stageBoundary (s + 1) := by
  have hk := layerStage_upper (layer n)
  have hindex := stageExponent_strictMono.monotone (Nat.add_le_add_right hstage 1)
  have hbound : layer n + 1 ≤ stageExponent (s + 1) := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hbound
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le hpow

theorem heightPointsAt_finite (F : PhaseEvolution) (s : ℕ) : (F.heightPointsAt s).Finite := by
  apply (Set.finite_Iio (stageBoundary (s + 3))).subset
  rintro n ⟨_, color, _, _, hstage, _⟩
  exact point_lt_stageBoundary hstage

theorem transitionPointsAt_finite (F : PhaseEvolution) (s : ℕ) :
    (F.transitionPointsAt s).Finite := by
  apply (Set.finite_Iio (stageBoundary (s + 1))).subset
  rintro n ⟨k, a, b, hstage, _, _, hhi, _⟩
  have hk := layerStage_upper k
  rw [hstage] at hk
  have hbound : k + 1 ≤ stageExponent (s + 1) := by omega
  exact hhi.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hbound)

theorem boundaryInterval_finite (F : PhaseEvolution) (k : ℕ) (a : ℚ) :
    (F.boundaryInterval k a).Finite := by
  apply (Set.finite_Iic ⌈(boundaryCenter k a : ℝ) + boundaryWidth (boundaryCenter k a)⌉₊).subset
  rintro n ⟨_, hwidth⟩
  have hupper := (le_abs_self ((n : ℝ) - boundaryCenter k a)).trans hwidth
  have hbound : (n : ℝ) ≤ (boundaryCenter k a : ℝ) + boundaryWidth (boundaryCenter k a) := by
    linarith
  exact_mod_cast hbound.trans (Nat.le_ceil _)

theorem boundaryWidth_le_self {v : ℝ} (hv : 1 ≤ v) : boundaryWidth v ≤ v := by
  have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hv
  have hbase : 1 ≤ 1 + Real.logb 2 v := by linarith
  have hden : (1 : ℝ) ≤ (1 + Real.logb 2 v) ^ 100 := one_le_pow₀ hbase
  unfold boundaryWidth
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

theorem rawGroupSupport_finite (F : PhaseEvolution)
    (hphase : ∀ k a, a ∈ F.phases k → (1 : ℚ) ≤ a ∧ a < 2)
    (label : GroupLabel) : (F.rawGroupSupport label).Finite := by
  classical
  have hboundary : ∀ k a n, n ∈ F.boundaryInterval k a →
      (n : ℝ) ≤ 2 * (boundaryCenter k a : ℝ) := by
    rintro k a n ⟨hselected, hwidth⟩
    have ha := hphase k a hselected.1
    have hcenter : (1 : ℝ) ≤ boundaryCenter k a := by
      have hpow : (1 : ℚ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have hq : (1 : ℚ) ≤ boundaryCenter k a := by
        unfold boundaryCenter
        nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr ha.1)]
      exact_mod_cast hq
    have hw := boundaryWidth_le_self hcenter
    have := (le_abs_self ((n : ℝ) - boundaryCenter k a)).trans hwidth
    linarith
  cases label with
  | operation s =>
    by_cases hs : isTransferStage s
    · simp only [rawGroupSupport, ite_eq_left hs]
      apply ((F.heightPointsAt_finite s).union (F.transitionPointsAt_finite s)).union
      apply (Set.finite_Iic (2 * stageBoundary (s + 5))).subset
      rintro n ⟨k, a, hrange, hn⟩
      have hcenter : (boundaryCenter k a : ℝ) < stageBoundary (s + 5) := by
        exact_mod_cast hrange.2
      have := hboundary k a n hn
      change n ≤ 2 * stageBoundary (s + 5)
      exact_mod_cast (by linarith : (n : ℝ) ≤ 2 * stageBoundary (s + 5))
    · simp [rawGroupSupport, hs]
  | change s =>
    by_cases hs : stageOperation s = some .changeSelections
    · simp only [rawGroupSupport, ite_eq_left hs]
      apply (Set.finite_Iic (2 ^ (stageExponent s + 5))).subset
      rintro n ⟨k, a, hrange, hn⟩
      have ha := hphase k a hn.1.1
      have hpow : (2 : ℚ) ^ k ≤ 2 ^ (stageExponent s + 3) :=
        pow_le_pow_right₀ (by norm_num) hrange.2
      have hcenter : (boundaryCenter k a : ℝ) ≤ (2 : ℝ) ^ (stageExponent s + 4) := by
        have hq : boundaryCenter k a ≤ (2 : ℚ) ^ (stageExponent s + 4) := by
          unfold boundaryCenter
          rw [show stageExponent s + 4 = (stageExponent s + 3) + 1 by omega, pow_succ]
          nlinarith [show (0 : ℚ) < 2 ^ k by positivity]
        exact_mod_cast hq
      have hupper := hboundary k a n hn
      have hnR : (n : ℝ) ≤ (2 : ℝ) ^ (stageExponent s + 5) := by
        rw [show stageExponent s + 5 = (stageExponent s + 4) + 1 by omega, pow_succ]
        nlinarith
      exact_mod_cast hnR
    · simp [rawGroupSupport, hs]
  | boundary k a =>
    by_cases hs : reservedBoundary k a
    · simp [rawGroupSupport, hs]
    · simpa [rawGroupSupport, hs] using F.boundaryInterval_finite k a

theorem groupSupport_finite (F : PhaseEvolution)
    (hphase : ∀ k a, a ∈ F.phases k → (1 : ℚ) ≤ a ∧ a < 2)
    (tailIndex : ℕ) (label : GroupLabel) : (F.groupSupport tailIndex label).Finite :=
  (F.rawGroupSupport_finite hphase label).inter_of_left _

theorem elementGroup_spec (F : PhaseEvolution) (tailIndex : ℕ)
    (hsplit : ∀ k a b, F.middleChild k = some (a, b) →
      stageOperation (layerStage k) = some .split)
    {n : ℕ} (hn : n ∈ F.transferred) (htail : stageBoundary tailIndex ≤ n) :
    n ∈ F.groupSupport tailIndex (F.elementGroup tailIndex n) := by
  unfold elementGroup
  apply Classical.epsilon_spec (p := fun label => n ∈ F.groupSupport tailIndex label)
  obtain ⟨label, hlabel⟩ := F.transferred_has_group hsplit hn
  exact ⟨label, hlabel, htail⟩

theorem groupMinimum_mem (F : PhaseEvolution) (tailIndex : ℕ) (label : GroupLabel)
    (hne : (F.groupSupport tailIndex label).Nonempty) :
    F.groupMinimum tailIndex label ∈ F.groupSupport tailIndex label := Nat.sInf_mem hne

theorem groupMinimum_le (F : PhaseEvolution) (tailIndex : ℕ) (label : GroupLabel)
    {n : ℕ} (hn : n ∈ F.groupSupport tailIndex label) :
    F.groupMinimum tailIndex label ≤ n := Nat.sInf_le hn

theorem liftedPoint_injective (tailIndex : ℕ) : Function.Injective (liftedPoint tailIndex) := by
  intro x y hxy
  have hpos : 1 ≤ stageBoundary tailIndex := Nat.one_le_two_pow
  unfold liftedPoint at hxy
  omega

theorem exceptionalLocalKey_injective (F : PhaseEvolution) (tailIndex : ℕ) :
    Function.Injective (F.exceptionalLocalKey tailIndex) := by
  intro x y hxy
  have haddress := congrArg (fun p : ℚᵒᵈ ×ₗ ℚ => (ofLex p).2) hxy
  exact binaryAddress_injective haddress

theorem exceptionalKey_injective (F : PhaseEvolution) (tailIndex : ℕ) :
    Function.Injective (F.exceptionalKey tailIndex) := by
  intro x y hxy
  have hlocal := congrArg (fun p : ℕ ×ₗ (ℚᵒᵈ ×ₗ ℚ) => (ofLex p).2) hxy
  exact liftedPoint_injective tailIndex (F.exceptionalLocalKey_injective tailIndex hlocal)

end PhaseEvolution

namespace PhaseGrid

theorem evolution_phase_bounds (k : ℕ) (a : ℚ) (ha : a ∈ evolution.phases k) :
    (1 : ℚ) ≤ a ∧ a < 2 := by
  have h := splitPhases_dyadic (completedSplits k) a ha
  exact ⟨h.1, h.2.1⟩

theorem evolution_child_stage (k : ℕ) (a b : ℚ) (hchild : evolution.middleChild k = some (a, b)) :
    stageOperation (layerStage k) = some .split := by
  classical
  by_cases hsplit : splitAtLayer k
  · exact hsplit.1
  · simp [evolution, hsplit] at hchild

theorem evolution_groupSupport_cover (tailIndex : ℕ) :
    (⋃ label, evolution.groupSupport tailIndex label) =
      evolution.transferred ∩ Set.Ici (stageBoundary tailIndex) :=
  evolution.groupSupport_cover tailIndex evolution_child_stage

theorem evolution_groupSupport_finite (tailIndex : ℕ) (label : GroupLabel) :
    (evolution.groupSupport tailIndex label).Finite :=
  evolution.groupSupport_finite evolution_phase_bounds tailIndex label

end PhaseGrid
end Erdos197Density

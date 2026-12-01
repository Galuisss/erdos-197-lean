import Erdos197Density.OperationGeometry
import Erdos197Density.Selection

namespace Erdos197Density
namespace PhaseEvolution

noncomputable section
open Classical

theorem elementGroup_eq_of_mem (F : PhaseEvolution) {tailIndex n : ℕ}
    (hdis : Pairwise (fun i j => Disjoint (F.groupSupport tailIndex i)
      (F.groupSupport tailIndex j))) {label : GroupLabel}
    (hn : n ∈ F.groupSupport tailIndex label) : F.elementGroup tailIndex n = label := by
  have he : n ∈ F.groupSupport tailIndex (F.elementGroup tailIndex n) :=
    Classical.epsilon_spec (p := fun label => n ∈ F.groupSupport tailIndex label) ⟨label, hn⟩
  by_contra hne
  exact Set.disjoint_left.mp (hdis hne) he hn

theorem exceptionalGroupIndex_eq_of_mem (F : PhaseEvolution) {tailIndex n : ℕ}
    (hdis : Pairwise (fun i j => Disjoint (F.groupSupport tailIndex i)
      (F.groupSupport tailIndex j))) {label : GroupLabel}
    (hn : n ∈ F.groupSupport tailIndex label) :
    F.exceptionalGroupIndex tailIndex n = F.groupMinimum tailIndex label := by
  simp only [exceptionalGroupIndex, F.elementGroup_eq_of_mem hdis hn]

theorem groupSupport_pairwise_mono (F : PhaseEvolution) {a b : ℕ} (hab : a ≤ b)
    (hdis : Pairwise (fun i j => Disjoint (F.groupSupport a i) (F.groupSupport a j))) :
    Pairwise (fun i j => Disjoint (F.groupSupport b i) (F.groupSupport b j)) := by
  intro i j hij
  apply (hdis hij).mono <;> rintro n ⟨hn, htail⟩ <;>
    exact ⟨hn, (stageBoundary_strictMono.monotone hab).trans htail⟩

theorem groupMinimum_ne_of_disjoint (F : PhaseEvolution) {tailIndex : ℕ}
    {i j : GroupLabel} (hdis : Disjoint (F.groupSupport tailIndex i) (F.groupSupport tailIndex j))
    (hi : (F.groupSupport tailIndex i).Nonempty) (hj : (F.groupSupport tailIndex j).Nonempty) :
    F.groupMinimum tailIndex i ≠ F.groupMinimum tailIndex j := by
  intro heq
  have hmem := F.groupMinimum_mem tailIndex i hi
  rw [heq] at hmem
  exact Set.disjoint_left.mp hdis hmem (F.groupMinimum_mem tailIndex j hj)

theorem groupMinimum_lt_of_support_lt (F : PhaseEvolution) {tailIndex : ℕ}
    {i j : GroupLabel} (hi : (F.groupSupport tailIndex i).Nonempty)
    (hj : (F.groupSupport tailIndex j).Nonempty)
    (horder : ∀ x ∈ F.groupSupport tailIndex i, ∀ y ∈ F.groupSupport tailIndex j, x < y) :
    F.groupMinimum tailIndex i < F.groupMinimum tailIndex j :=
  horder _ (F.groupMinimum_mem tailIndex i hi) _ (F.groupMinimum_mem tailIndex j hj)

theorem exceptionalGroupIndex_lt_of_before_support (F : PhaseEvolution) {tailIndex x : ℕ}
    (hdis : Pairwise (fun i j => Disjoint (F.groupSupport tailIndex i)
      (F.groupSupport tailIndex j))) {i j : GroupLabel}
    (hx : x ∈ F.groupSupport tailIndex i) (hj : (F.groupSupport tailIndex j).Nonempty)
    (hbefore : ∀ y ∈ F.groupSupport tailIndex j, x < y) :
    F.exceptionalGroupIndex tailIndex x < F.groupMinimum tailIndex j := by
  rw [F.exceptionalGroupIndex_eq_of_mem hdis hx]
  exact (F.groupMinimum_le tailIndex i hx).trans_lt
    (hbefore _ (F.groupMinimum_mem tailIndex j hj))

theorem groupMinimum_lt_iff_of_ordered (F : PhaseEvolution) {tailIndex : ℕ} {i j : GroupLabel}
    (hi : (F.groupSupport tailIndex i).Nonempty) (hj : (F.groupSupport tailIndex j).Nonempty)
    (horder : (∀ x ∈ F.groupSupport tailIndex i, ∀ y ∈ F.groupSupport tailIndex j, x < y) ∨
      (∀ x ∈ F.groupSupport tailIndex j, ∀ y ∈ F.groupSupport tailIndex i, x < y)) :
    F.groupMinimum tailIndex i < F.groupMinimum tailIndex j ↔
      ∀ x ∈ F.groupSupport tailIndex i, ∀ y ∈ F.groupSupport tailIndex j, x < y := by
  constructor
  · intro hmin
    rcases horder with h | h
    · exact h
    · exact False.elim (lt_asymm hmin (F.groupMinimum_lt_of_support_lt hj hi h))
  · exact F.groupMinimum_lt_of_support_lt hi hj

theorem exceptionalGroupIndex_lt_iff_of_ordered (F : PhaseEvolution) {tailIndex x y : ℕ}
    (hdis : Pairwise (fun i j => Disjoint (F.groupSupport tailIndex i)
      (F.groupSupport tailIndex j))) {i j : GroupLabel}
    (hx : x ∈ F.groupSupport tailIndex i) (hy : y ∈ F.groupSupport tailIndex j)
    (horder : (∀ a ∈ F.groupSupport tailIndex i, ∀ b ∈ F.groupSupport tailIndex j, a < b) ∨
      (∀ a ∈ F.groupSupport tailIndex j, ∀ b ∈ F.groupSupport tailIndex i, a < b)) :
    F.exceptionalGroupIndex tailIndex x < F.exceptionalGroupIndex tailIndex y ↔ x < y := by
  rw [F.exceptionalGroupIndex_eq_of_mem hdis hx, F.exceptionalGroupIndex_eq_of_mem hdis hy]
  constructor
  · intro hmin
    exact (F.groupMinimum_lt_iff_of_ordered ⟨x, hx⟩ ⟨y, hy⟩ horder).mp hmin x hx y hy
  · intro hxy
    rcases horder with h | h
    · exact F.groupMinimum_lt_of_support_lt ⟨x, hx⟩ ⟨y, hy⟩ h
    · exact False.elim (lt_asymm hxy (h y hy x hx))

end
end PhaseEvolution

namespace PhaseGrid

open PhaseEvolution
open Classical

private theorem changeStage_mod_twenty {s : ℕ}
    (hs : stageOperation s = some .changeSelections) : s % 20 = 0 ∧ 40 ≤ s := by
  unfold stageOperation at hs
  split_ifs at hs <;> simp_all; omega

private theorem boundaryInterval_point_bounds {k n : ℕ} {a : ℚ}
    (hn : n ∈ evolution.boundaryInterval k a) (hn4 : 4 ≤ n) :
    (PhaseEvolution.boundaryCenter k a : ℝ) / 2 ≤ n ∧
      (n : ℝ) ≤ 2 * (PhaseEvolution.boundaryCenter k a : ℝ) := by
  have hu := (evolution.boundaryInterval_center_bounds evolution_phase_bounds hn).2
  have hn4R : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hc : (2 : ℝ) ≤ PhaseEvolution.boundaryCenter k a := by linarith
  have hl := evolution.boundaryInterval_center_lower hn hc
  exact ⟨by linarith, hu⟩

private theorem boundaryInterval_center_lt {k n : ℕ} {a : ℚ}
    (hn : n ∈ evolution.boundaryInterval k a) :
    PhaseEvolution.boundaryCenter k a < (2 : ℚ) ^ (k + 1) := by
  have ha := (evolution_phase_bounds k a hn.1.1).2
  dsimp only [PhaseEvolution.boundaryCenter]
  rw [pow_succ]
  exact mul_lt_mul_of_pos_left ha (by positivity)

private theorem change_interval_center_bounds {s k n : ℕ} {a : ℚ}
    (hs : stageOperation s = some .changeSelections) (hrange : inChangeRange s k)
    (hn : n ∈ evolution.boundaryInterval k a) :
    (stageBoundary (s - 1) : ℚ) ≤ PhaseEvolution.boundaryCenter k a ∧
      PhaseEvolution.boundaryCenter k a < stageBoundary (s + 1) := by
  have hs40 := (changeStage_mod_twenty hs).2
  have hlen := stageLength_ge (s - 1)
  have hExp : stageExponent s = stageExponent (s - 1) + stageLength (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, stageExponent]
  have hlen' := stageLength_ge s
  have hkl : stageExponent (s - 1) ≤ k := by
    have := hrange.1
    omega
  have hkh : k + 1 ≤ stageExponent (s + 1) := by
    have := hrange.2
    rw [stageExponent]
    omega
  have ha := (evolution_phase_bounds k a hn.1.1).1
  constructor
  · have hp : (2 : ℚ) ^ stageExponent (s - 1) ≤ (2 : ℚ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hkl
    simp only [stageBoundary, Nat.cast_pow, Nat.cast_ofNat, boundaryCenter]
    nlinarith [show (0 : ℚ) < 2 ^ k by positivity]
  · have hp : (2 : ℚ) ^ (k + 1) ≤ (2 : ℚ) ^ stageExponent (s + 1) :=
      pow_le_pow_right₀ (by norm_num) hkh
    simpa only [stageBoundary, Nat.cast_pow, Nat.cast_ofNat] using (boundaryInterval_center_lt hn).trans_le hp

private theorem stageGroup_bounds {s n : ℕ}
    (hn : n ∈ evolution.rawGroupSupport (.operation s) ∪
      evolution.rawGroupSupport (.change s)) (hn4 : 4 ≤ n) :
    stageBoundary (s - 6) ≤ n ∧ n < stageBoundary (s + 6) := by
  have hs20 : 20 ≤ s := by
    rcases hn with ho | hc
    · by_cases hs : isTransferStage s
      · exact transferStage_ge s hs
      · simp [rawGroupSupport, hs] at ho
    · by_cases hs : stageOperation s = some .changeSelections
      · exact le_trans (by decide : 20 ≤ 40) (changeStage_mod_twenty hs).2
      · simp [rawGroupSupport, hs] at hc
  have hboundary : ∀ k a, n ∈ evolution.boundaryInterval k a →
      (stageBoundary (s - 5) : ℚ) ≤ PhaseEvolution.boundaryCenter k a →
      PhaseEvolution.boundaryCenter k a < stageBoundary (s + 5) →
      stageBoundary (s - 6) ≤ n ∧ n < stageBoundary (s + 6) := by
    intro k a hn hlo hhi
    have hpoint := boundaryInterval_point_bounds hn hn4
    have hgapLow : 2 * stageBoundary (s - 6) ≤ stageBoundary (s - 5) := by
      have h := stageBoundary_gap (s - 6)
      rw [show s - 6 + 1 = s - 5 by omega] at h
      omega
    have hgapHigh : 2 * stageBoundary (s + 5) ≤ stageBoundary (s + 6) := by
      have h := stageBoundary_gap (s + 5)
      rw [show s + 5 + 1 = s + 6 by omega] at h
      omega
    have hloR : (stageBoundary (s - 5) : ℝ) ≤ PhaseEvolution.boundaryCenter k a := by exact_mod_cast hlo
    have hhiR : (PhaseEvolution.boundaryCenter k a : ℝ) < stageBoundary (s + 5) := by exact_mod_cast hhi
    constructor
    · have hgapR : (2 : ℝ) * stageBoundary (s - 6) ≤ stageBoundary (s - 5) := by exact_mod_cast hgapLow
      exact_mod_cast (by linarith : (stageBoundary (s - 6) : ℝ) ≤ n)
    · have hgapR : (2 : ℝ) * stageBoundary (s + 5) ≤ stageBoundary (s + 6) := by exact_mod_cast hgapHigh
      exact_mod_cast (by linarith : (n : ℝ) < stageBoundary (s + 6))
  rcases hn with hn | hn
  · by_cases hs : isTransferStage s
    · simp only [rawGroupSupport, ite_eq_left hs, Set.mem_union] at hn
      rcases hn with hn | ⟨k, a, hrange, hn⟩
      · have hp := evolution.operation_point_bounds hs hn
        exact ⟨(stageBoundary_strictMono.monotone (by omega : s - 6 ≤ s - 3)).trans hp.1,
          hp.2.trans_le (stageBoundary_strictMono.monotone (by omega : s + 3 ≤ s + 6))⟩
      · exact hboundary k a hn hrange.1 hrange.2
    · simp [rawGroupSupport, hs] at hn
  · by_cases hs : stageOperation s = some .changeSelections
    · simp only [rawGroupSupport, ite_eq_left hs, Set.mem_ofPred_eq] at hn
      obtain ⟨k, a, hrange, hn⟩ := hn
      have hc := change_interval_center_bounds hs hrange hn
      have hlo : (stageBoundary (s - 5) : ℚ) ≤ stageBoundary (s - 1) := by
        exact_mod_cast stageBoundary_strictMono.monotone (show s - 5 ≤ s - 1 by omega)
      have hhi : (stageBoundary (s + 1) : ℚ) ≤ stageBoundary (s + 5) := by
        exact_mod_cast stageBoundary_strictMono.monotone (show s + 1 ≤ s + 5 by omega)
      exact hboundary k a hn (hlo.trans hc.1) (hc.2.trans_le hhi)
    · simp [rawGroupSupport, hs] at hn

private theorem stageGroup_active {s n : ℕ}
    (hn : n ∈ evolution.rawGroupSupport (.operation s) ∪
      evolution.rawGroupSupport (.change s)) : s % 20 = 0 := by
  rcases hn with hn | hn
  · by_cases hs : isTransferStage s
    · exact transferStage_mod_twenty hs
    · simp [rawGroupSupport, hs] at hn
  · by_cases hs : stageOperation s = some .changeSelections
    · exact (changeStage_mod_twenty hs).1
    · simp [rawGroupSupport, hs] at hn

private theorem stageGroup_lt {s t n m : ℕ}
    (hn : n ∈ evolution.rawGroupSupport (.operation s) ∪ evolution.rawGroupSupport (.change s))
    (hm : m ∈ evolution.rawGroupSupport (.operation t) ∪ evolution.rawGroupSupport (.change t))
    (hn4 : 4 ≤ n) (hm4 : 4 ≤ m) (hst : s < t) : n < m := by
  have hs := stageGroup_active hn
  have ht := stageGroup_active hm
  have hgap : s + 6 ≤ t - 6 := by omega
  have hb := stageBoundary_strictMono.monotone hgap
  have hnB := stageGroup_bounds hn hn4
  have hmB := stageGroup_bounds hm hm4
  omega

private theorem operation_change_ne {s t n m : ℕ}
    (hn : n ∈ evolution.rawGroupSupport (.operation s))
    (hm : m ∈ evolution.rawGroupSupport (.change t)) : s ≠ t := by
  intro heq
  subst t
  by_cases hs : isTransferStage s
  · by_cases ht : stageOperation s = some .changeSelections
    · rcases hs with hs | ⟨color, hs⟩ <;> rw [ht] at hs <;> cases hs
    · simp [rawGroupSupport, ht] at hm
  · simp [rawGroupSupport, hs] at hn

private theorem boundary_group_mem {k n : ℕ} {a : ℚ}
    (hn : n ∈ evolution.rawGroupSupport (.boundary k a)) :
    ¬ reservedBoundary k a ∧ n ∈ evolution.boundaryInterval k a := by
  by_cases hres : reservedBoundary k a
  · simp [rawGroupSupport, hres] at hn
  · exact ⟨hres, by simpa [rawGroupSupport, hres] using hn⟩

private theorem boundary_group_operation_disjoint {X : ℕ}
    (hX : ∀ n, X ≤ n → ∀ k l a c, n ∈ evolution.boundaryInterval k a →
      n ∈ evolution.boundaryInterval l c →
        PhaseEvolution.boundaryCenter k a = PhaseEvolution.boundaryCenter l c)
    {n s k : ℕ} {a : ℚ} (hlarge : X ≤ n)
    (hn : n ∈ evolution.rawGroupSupport (.boundary k a))
    (hm : n ∈ evolution.rawGroupSupport (.operation s)) : False := by
  obtain ⟨hres, hna⟩ := boundary_group_mem hn
  by_cases hs : isTransferStage s
  · simp only [rawGroupSupport, ite_eq_left hs, Set.mem_union] at hm
    rcases hm with hm | ⟨l, c, hrange, hmc⟩
    · have hb := evolution.operation_point_bounds hs hm
      have hl : stageBoundary (s - 4) ≤ n :=
        (stageBoundary_strictMono.monotone (by omega : s - 4 ≤ s - 3)).trans hb.1
      have hh : n < stageBoundary (s + 4) :=
        hb.2.trans_le (stageBoundary_strictMono.monotone (by omega : s + 3 ≤ s + 4))
      exact hres (Or.inl ⟨s, hs, boundaryInterval_range_of_operation_window hs hna hl hh⟩)
    · obtain ⟨rfl, rfl⟩ := boundary_representation_eq hna.1.1 hmc.1.1
        (hX n hlarge k l a c hna hmc)
      exact hres (Or.inl ⟨s, hs, hrange⟩)
  · simp [rawGroupSupport, hs] at hm

private theorem boundary_group_change_disjoint {X : ℕ}
    (hX : ∀ n, X ≤ n → ∀ k l a c, n ∈ evolution.boundaryInterval k a →
      n ∈ evolution.boundaryInterval l c →
        PhaseEvolution.boundaryCenter k a = PhaseEvolution.boundaryCenter l c)
    {n s k : ℕ} {a : ℚ} (hlarge : X ≤ n)
    (hn : n ∈ evolution.rawGroupSupport (.boundary k a))
    (hm : n ∈ evolution.rawGroupSupport (.change s)) : False := by
  obtain ⟨hres, hna⟩ := boundary_group_mem hn
  by_cases hs : stageOperation s = some .changeSelections
  · simp only [rawGroupSupport, ite_eq_left hs, Set.mem_ofPred_eq] at hm
    obtain ⟨l, c, hrange, hmc⟩ := hm
    obtain ⟨rfl, rfl⟩ := boundary_representation_eq hna.1.1 hmc.1.1
      (hX n hlarge k l a c hna hmc)
    exact hres (Or.inr ⟨s, hs, hrange⟩)
  · simp [rawGroupSupport, hs] at hm

private theorem interval_lt_of_center_lt {X : ℕ}
    (hX : ∀ n m, X ≤ n → n ≤ m → ∀ k l a c,
      n ∈ evolution.boundaryInterval k a → m ∈ evolution.boundaryInterval l c →
        PhaseEvolution.boundaryCenter k a ≤ PhaseEvolution.boundaryCenter l c)
    {n m k l : ℕ} {a c : ℚ} (hn : n ∈ evolution.boundaryInterval k a)
    (hm : m ∈ evolution.boundaryInterval l c) (hmX : X ≤ m)
    (hc : PhaseEvolution.boundaryCenter k a < PhaseEvolution.boundaryCenter l c) : n < m := by
  by_contra h
  exact (not_le_of_gt hc) (hX m n hmX (le_of_not_gt h) l k c a hm hn)

private theorem boundaryCenter_lt_of_layer_lt {k l : ℕ} {a c : ℚ}
    (ha : a ∈ evolution.phases k) (hc : c ∈ evolution.phases l) (hkl : k < l) :
    PhaseEvolution.boundaryCenter k a < PhaseEvolution.boundaryCenter l c := by
  by_contra h
  have hlk := phase_exponent_le_of_le (evolution_phase_bounds l c hc).1
    (evolution_phase_bounds k a ha).2
    (by simpa only [PhaseEvolution.boundaryCenter, mul_comm] using (le_of_not_gt h))
  omega

private theorem boundary_operation_order {X tailIndex s k : ℕ} {a : ℚ}
    (hX : ∀ n m, X ≤ n → n ≤ m → ∀ k l a c,
      n ∈ evolution.boundaryInterval k a → m ∈ evolution.boundaryInterval l c →
        PhaseEvolution.boundaryCenter k a ≤ PhaseEvolution.boundaryCenter l c)
    (htailX : X ≤ stageBoundary tailIndex) (htail4 : 4 ≤ stageBoundary tailIndex)
    (hs : isTransferStage s) (hres : ¬ reservedBoundary k a) :
    (∀ x ∈ evolution.groupSupport tailIndex (.boundary k a),
      ∀ y ∈ evolution.groupSupport tailIndex (.operation s), x < y) ∨
    (∀ x ∈ evolution.groupSupport tailIndex (.operation s),
      ∀ y ∈ evolution.groupSupport tailIndex (.boundary k a), x < y) := by
  have hs20 := transferStage_ge s hs
  have hnot : ¬ inOperationRange s k a := fun hr => hres (Or.inl ⟨s, hs, hr⟩)
  rcases lt_or_ge (PhaseEvolution.boundaryCenter k a) (stageBoundary (s - 5) : ℚ) with hlo | hlo
  · left
    intro x hx y hy
    have hxI := (boundary_group_mem hx.1).2
    have hyraw := hy.1
    simp only [rawGroupSupport, ite_eq_left hs, Set.mem_union] at hyraw
    rcases hyraw with hyop | ⟨l, c, hrange, hyI⟩
    · have hyB := evolution.operation_point_bounds hs hyop
      have hxB := (boundaryInterval_point_bounds hxI (htail4.trans hx.2)).2
      have hgap : 2 * stageBoundary (s - 5) ≤ stageBoundary (s - 3) := by
        have hh := stageBoundary_gap (s - 5)
        have hm := stageBoundary_strictMono.monotone (show s - 5 + 1 ≤ s - 3 by omega)
        omega
      have hloR : (PhaseEvolution.boundaryCenter k a : ℝ) < stageBoundary (s - 5) := by exact_mod_cast hlo
      have hgapR : (2 : ℝ) * stageBoundary (s - 5) ≤ stageBoundary (s - 3) := by exact_mod_cast hgap
      have hyR : (stageBoundary (s - 3) : ℝ) ≤ y := by exact_mod_cast hyB.1
      exact_mod_cast (by linarith : (x : ℝ) < y)
    · exact interval_lt_of_center_lt hX hxI hyI (htailX.trans hy.2) (hlo.trans_le hrange.1)
  · have hhi : (stageBoundary (s + 5) : ℚ) ≤ PhaseEvolution.boundaryCenter k a := by
      by_contra h
      exact hnot ⟨hlo, lt_of_not_ge h⟩
    right
    intro x hx y hy
    have hyI := (boundary_group_mem hy.1).2
    have hxraw := hx.1
    simp only [rawGroupSupport, ite_eq_left hs, Set.mem_union] at hxraw
    rcases hxraw with hxop | ⟨l, c, hrange, hxI⟩
    · have hxB := evolution.operation_point_bounds hs hxop
      have hyB := (boundaryInterval_point_bounds hyI (htail4.trans hy.2)).1
      have hgap : 2 * stageBoundary (s + 3) ≤ stageBoundary (s + 5) := by
        have hh := stageBoundary_gap (s + 3)
        have hm := stageBoundary_strictMono.monotone (show s + 3 + 1 ≤ s + 5 by omega)
        omega
      have hhiR : (stageBoundary (s + 5) : ℝ) ≤ PhaseEvolution.boundaryCenter k a := by exact_mod_cast hhi
      have hgapR : (2 : ℝ) * stageBoundary (s + 3) ≤ stageBoundary (s + 5) := by exact_mod_cast hgap
      have hxR : (x : ℝ) < stageBoundary (s + 3) := by exact_mod_cast hxB.2
      exact_mod_cast (by linarith : (x : ℝ) < y)
    · exact interval_lt_of_center_lt hX hxI hyI (htailX.trans hy.2) (hrange.2.trans_le hhi)

private theorem boundary_change_order {X tailIndex s k : ℕ} {a : ℚ}
    (hX : ∀ n m, X ≤ n → n ≤ m → ∀ k l a c,
      n ∈ evolution.boundaryInterval k a → m ∈ evolution.boundaryInterval l c →
        PhaseEvolution.boundaryCenter k a ≤ PhaseEvolution.boundaryCenter l c)
    (htailX : X ≤ stageBoundary tailIndex)
    (hs : stageOperation s = some .changeSelections) (hres : ¬ reservedBoundary k a) :
    (∀ x ∈ evolution.groupSupport tailIndex (.boundary k a),
      ∀ y ∈ evolution.groupSupport tailIndex (.change s), x < y) ∨
    (∀ x ∈ evolution.groupSupport tailIndex (.change s),
      ∀ y ∈ evolution.groupSupport tailIndex (.boundary k a), x < y) := by
  have hnot : ¬ inChangeRange s k := fun hr => hres (Or.inr ⟨s, hs, hr⟩)
  rcases lt_or_ge k (stageExponent s - 2) with hlo | hlo
  · left
    intro x hx y hy
    have hxI := (boundary_group_mem hx.1).2
    have hyraw := hy.1
    simp only [rawGroupSupport, ite_eq_left hs, Set.mem_ofPred_eq] at hyraw
    obtain ⟨l, c, hrange, hyI⟩ := hyraw
    exact interval_lt_of_center_lt hX hxI hyI (htailX.trans hy.2)
      (boundaryCenter_lt_of_layer_lt hxI.1.1 hyI.1.1 (hlo.trans_le hrange.1))
  · have hhi : stageExponent s + 3 < k := by
      by_contra h
      exact hnot ⟨hlo, le_of_not_gt h⟩
    right
    intro x hx y hy
    have hyI := (boundary_group_mem hy.1).2
    have hxraw := hx.1
    simp only [rawGroupSupport, ite_eq_left hs, Set.mem_ofPred_eq] at hxraw
    obtain ⟨l, c, hrange, hxI⟩ := hxraw
    exact interval_lt_of_center_lt hX hxI hyI (htailX.trans hy.2)
      (boundaryCenter_lt_of_layer_lt hxI.1.1 hyI.1.1 (hrange.2.trans_lt hhi))

/-- All sufficiently late exceptional supports are pairwise disjoint. -/
theorem eventually_groupSupport_pairwiseDisjoint : ∃ tail₀ : ℕ, ∀ tailIndex : ℕ,
    tail₀ ≤ tailIndex → Pairwise (fun i j => Disjoint
      (evolution.groupSupport tailIndex i) (evolution.groupSupport tailIndex j)) := by
  obtain ⟨X, hX⟩ := eventually_boundary_center_unique
  refine ⟨max X 4, ?_⟩
  intro tailIndex htail i j hij
  apply Set.disjoint_left.mpr
  intro n hni hnj
  have hnlarge : X ≤ n := (le_max_left X 4).trans
    (htail.trans (stageBoundary_strictMono.le_apply.trans hni.2))
  have hn4 : 4 ≤ n := (le_max_right X 4).trans
    (htail.trans (stageBoundary_strictMono.le_apply.trans hni.2))
  have hst : ∀ s t, n ∈ evolution.rawGroupSupport (.operation s) ∪ evolution.rawGroupSupport (.change s) →
      n ∈ evolution.rawGroupSupport (.operation t) ∪ evolution.rawGroupSupport (.change t) → s = t := by
    intro s t hs ht
    apply le_antisymm <;> by_contra h
    · exact (lt_irrefl n) (stageGroup_lt ht hs hn4 hn4 (lt_of_not_ge h))
    · exact (lt_irrefl n) (stageGroup_lt hs ht hn4 hn4 (lt_of_not_ge h))
  cases i with
  | operation s =>
    cases j with
    | operation t => exact hij (congrArg GroupLabel.operation (hst s t (Or.inl hni.1) (Or.inl hnj.1)))
    | change t => exact operation_change_ne hni.1 hnj.1 (hst s t (Or.inl hni.1) (Or.inr hnj.1))
    | boundary k a => exact boundary_group_operation_disjoint hX hnlarge hnj.1 hni.1
  | change s =>
    cases j with
    | operation t => exact operation_change_ne hnj.1 hni.1 (hst t s (Or.inl hnj.1) (Or.inr hni.1))
    | change t => exact hij (congrArg GroupLabel.change (hst s t (Or.inr hni.1) (Or.inr hnj.1)))
    | boundary k a => exact boundary_group_change_disjoint hX hnlarge hnj.1 hni.1
  | boundary k a =>
    cases j with
    | operation s => exact boundary_group_operation_disjoint hX hnlarge hni.1 hnj.1
    | change s => exact boundary_group_change_disjoint hX hnlarge hni.1 hnj.1
    | boundary l c =>
      have hna := (boundary_group_mem hni.1).2
      have hnc := (boundary_group_mem hnj.1).2
      obtain ⟨rfl, rfl⟩ := boundary_representation_eq hna.1.1 hnc.1.1
        (hX n hnlarge k l a c hna hnc)
      exact hij rfl

private theorem operation_mem_active {s n : ℕ}
    (hn : n ∈ evolution.rawGroupSupport (.operation s)) : isTransferStage s := by
  by_contra hs
  simp [rawGroupSupport, hs] at hn

private theorem change_mem_active {s n : ℕ}
    (hn : n ∈ evolution.rawGroupSupport (.change s)) :
    stageOperation s = some .changeSelections := by
  by_contra hs
  simp [rawGroupSupport, hs] at hn

/-- Distinct nonempty late groups occur as whole blocks in numerical order. -/
theorem eventually_groupSupport_ordered : ∃ tail₀ : ℕ, ∀ tailIndex : ℕ, tail₀ ≤ tailIndex →
    ∀ i j : GroupLabel, i ≠ j →
      (evolution.groupSupport tailIndex i).Nonempty →
      (evolution.groupSupport tailIndex j).Nonempty →
      (∀ x ∈ evolution.groupSupport tailIndex i, ∀ y ∈ evolution.groupSupport tailIndex j, x < y) ∨
      (∀ x ∈ evolution.groupSupport tailIndex j, ∀ y ∈ evolution.groupSupport tailIndex i, x < y) := by
  obtain ⟨X, hX⟩ := eventually_boundary_centers_ordered
  refine ⟨max X 4, ?_⟩
  intro tailIndex htail i j hij ⟨ni, hni⟩ ⟨nj, hnj⟩
  have htailX : X ≤ stageBoundary tailIndex :=
    (le_max_left X 4).trans (htail.trans stageBoundary_strictMono.le_apply)
  have htail4 : 4 ≤ stageBoundary tailIndex :=
    (le_max_right X 4).trans (htail.trans stageBoundary_strictMono.le_apply)
  have hstage : ∀ s t, s < t →
      ∀ x ∈ evolution.groupSupport tailIndex (.operation s) ∪ evolution.groupSupport tailIndex (.change s),
      ∀ y ∈ evolution.groupSupport tailIndex (.operation t) ∪ evolution.groupSupport tailIndex (.change t), x < y := by
    intro s t hst x hx y hy
    have hxraw : x ∈ evolution.rawGroupSupport (.operation s) ∪ evolution.rawGroupSupport (.change s) :=
      hx.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hyraw : y ∈ evolution.rawGroupSupport (.operation t) ∪ evolution.rawGroupSupport (.change t) :=
      hy.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hx4 : 4 ≤ x := htail4.trans (hx.elim (fun h => h.2) (fun h => h.2))
    have hy4 : 4 ≤ y := htail4.trans (hy.elim (fun h => h.2) (fun h => h.2))
    exact stageGroup_lt hxraw hyraw hx4 hy4 hst
  cases i with
  | operation s =>
    cases j with
    | operation t =>
      have hne : s ≠ t := fun h => hij (congrArg GroupLabel.operation h)
      rcases lt_or_gt_of_ne hne with hst | hts
      · exact Or.inl (fun x hx y hy => hstage s t hst x (Or.inl hx) y (Or.inl hy))
      · exact Or.inr (fun x hx y hy => hstage t s hts x (Or.inl hx) y (Or.inl hy))
    | change t =>
      have hne := operation_change_ne hni.1 hnj.1
      rcases lt_or_gt_of_ne hne with hst | hts
      · exact Or.inl (fun x hx y hy => hstage s t hst x (Or.inl hx) y (Or.inr hy))
      · exact Or.inr (fun x hx y hy => hstage t s hts x (Or.inr hx) y (Or.inl hy))
    | boundary k a =>
      exact (boundary_operation_order hX htailX htail4 (operation_mem_active hni.1)
        (boundary_group_mem hnj.1).1).symm
  | change s =>
    cases j with
    | operation t =>
      have hne := operation_change_ne hnj.1 hni.1
      rcases lt_or_gt_of_ne hne with hts | hst
      · exact Or.inr (fun x hx y hy => hstage t s hts x (Or.inl hx) y (Or.inr hy))
      · exact Or.inl (fun x hx y hy => hstage s t hst x (Or.inr hx) y (Or.inl hy))
    | change t =>
      have hne : s ≠ t := fun h => hij (congrArg GroupLabel.change h)
      rcases lt_or_gt_of_ne hne with hst | hts
      · exact Or.inl (fun x hx y hy => hstage s t hst x (Or.inr hx) y (Or.inr hy))
      · exact Or.inr (fun x hx y hy => hstage t s hts x (Or.inr hx) y (Or.inr hy))
    | boundary k a =>
      exact (boundary_change_order hX htailX (change_mem_active hni.1)
        (boundary_group_mem hnj.1).1).symm
  | boundary k a =>
    cases j with
    | operation s =>
      exact boundary_operation_order hX htailX htail4 (operation_mem_active hnj.1)
        (boundary_group_mem hni.1).1
    | change s =>
      exact boundary_change_order hX htailX (change_mem_active hnj.1)
        (boundary_group_mem hni.1).1
    | boundary l c =>
      have hnia := (boundary_group_mem hni.1).2
      have hnjc := (boundary_group_mem hnj.1).2
      have hne : PhaseEvolution.boundaryCenter k a ≠ PhaseEvolution.boundaryCenter l c := by
        intro heq
        obtain ⟨rfl, rfl⟩ := boundary_representation_eq hnia.1.1 hnjc.1.1 heq
        exact hij rfl
      rcases lt_or_gt_of_ne hne with hac | hca
      · left
        intro x hx y hy
        exact interval_lt_of_center_lt hX (boundary_group_mem hx.1).2 (boundary_group_mem hy.1).2
          (htailX.trans hy.2) hac
      · right
        intro x hx y hy
        exact interval_lt_of_center_lt hX (boundary_group_mem hx.1).2 (boundary_group_mem hy.1).2
          (htailX.trans hy.2) hca

theorem eventually_groupMinimum_lt_iff : ∃ tail₀ : ℕ, ∀ tailIndex : ℕ, tail₀ ≤ tailIndex →
    ∀ i j : GroupLabel, i ≠ j →
      (evolution.groupSupport tailIndex i).Nonempty →
      (evolution.groupSupport tailIndex j).Nonempty →
      (evolution.groupMinimum tailIndex i < evolution.groupMinimum tailIndex j ↔
        ∀ x ∈ evolution.groupSupport tailIndex i, ∀ y ∈ evolution.groupSupport tailIndex j, x < y) := by
  obtain ⟨tail₀, htail₀⟩ := eventually_groupSupport_ordered
  refine ⟨tail₀, ?_⟩
  intro tailIndex htail i j hij hi hj
  exact evolution.groupMinimum_lt_iff_of_ordered hi hj (htail₀ tailIndex htail i j hij hi hj)

end PhaseGrid
end Erdos197Density

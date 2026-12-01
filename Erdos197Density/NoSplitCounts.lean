import Erdos197Density.NoSplitOrder
import Erdos197Density.HeightCounts

namespace Erdos197Density
namespace PhaseGrid

open Classical PhaseEvolution TransferCounts

private theorem dyadic_width_le_center (l : ℕ) : boundaryWidth ((2 : ℝ) ^ l) ≤ (2 : ℝ) ^ l := by
  rw [boundaryWidth_dyadic]
  exact div_le_self (by positivity) (one_le_pow₀ (by exact_mod_cast (show 1 ≤ 1 + l by omega)))

theorem noSplit_boundary_layer_count (k X : ℕ) (hk : 2 ≤ k) (hX : X ≤ 2 ^ (k + 1)) :
    (layerResidueCount noSplitEvolution.boundaryPoints k X 1 0 : ℝ) ≤
      24 * (2 : ℝ) ^ k / k + 9 := by
  let P : ℝ := 2 ^ k
  let J := Finset.Icc (k - 1) (k + 1)
  let B : ℕ → Finset ℕ := fun l : ℕ => (Finset.Ico (2 ^ k) X).filter
    (fun n => |(n : ℝ) - (2 : ℝ) ^ l| ≤ boundaryWidth ((2 : ℝ) ^ l))
  let T := (Finset.Ico (2 ^ k) X).filter
    (fun n => n ∈ noSplitEvolution.boundaryPoints ∧ n % 1 = 0 % 1)
  have hP : 0 < P := by dsimp [P]; positivity
  have hsubset : T ⊆ J.biUnion B := by
    intro n hn
    obtain ⟨hnBounds, hnG, _⟩ := Finset.mem_filter.mp hn
    obtain ⟨l, a, hsel, hdist⟩ := hnG
    have ha : a = 1 := by simpa [noSplitEvolution] using hsel.1
    subst a
    norm_num only [Rat.cast_one, mul_one] at hdist
    have hnb := Finset.mem_Ico.mp hnBounds
    have hnlo : P ≤ (n : ℝ) := by dsimp [P]; exact_mod_cast hnb.1
    have hnhi : (n : ℝ) < 2 * P := by
      have hq : (n : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hnb.2.trans_le hX
      simpa [pow_succ, P, mul_comm] using hq
    have hwidth := dyadic_width_le_center l
    have habs := abs_le.mp hdist
    have hlower : k - 1 ≤ l := by
      by_contra h
      have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show l + 2 ≤ k by omega)
      rw [pow_add] at hpow
      norm_num at hpow
      change (2 : ℝ) ^ l * 4 ≤ P at hpow
      linarith
    have hupper : l ≤ k + 1 := by
      by_contra h
      have hl : 1 ≤ l := by omega
      have hcenter : (2 : ℝ) ≤ 2 ^ l := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hl
      have hw := boundaryWidth_le_quarter hcenter
      have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show k + 2 ≤ l by omega)
      rw [pow_add] at hpow
      norm_num at hpow
      change P * 4 ≤ (2 : ℝ) ^ l at hpow
      linarith
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_Icc.mpr ⟨hlower, hupper⟩,
      Finset.mem_filter.mpr ⟨hnBounds, hdist⟩⟩
  have hBbound : ∀ l ∈ J, ((B l).card : ℝ) ≤ 8 * P / k + 3 := by
    intro l hl
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hl
    have hlpos : 0 < l := by omega
    have hlR : (0 : ℝ) < l := by exact_mod_cast hlpos
    have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hscale : (k : ℝ) ≤ 2 * l := by exact_mod_cast (by omega : k ≤ 2 * l)
    have hcenter : (2 : ℝ) ^ l ≤ 2 * P := by
      have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hhi
      simpa [pow_succ, P, mul_comm] using hp
    have hdenNat : l ≤ (1 + l) ^ 100 := (by omega : l ≤ 1 + l).trans (Nat.le_self_pow (by decide) _)
    have hden : (l : ℝ) ≤ (1 + (l : ℝ)) ^ 100 := by exact_mod_cast hdenNat
    have hwidth : boundaryWidth ((2 : ℝ) ^ l) ≤ 4 * P / k := by
      calc
        _ ≤ (2 : ℝ) ^ l / l := by
          rw [boundaryWidth_dyadic]
          exact div_le_div_of_nonneg_left (by positivity) hlR hden
        _ ≤ (2 * P) / l := div_le_div_of_nonneg_right hcenter hlR.le
        _ ≤ _ := (div_le_div_iff₀ hlR hkR).mpr (by nlinarith)
    have hw0 := boundaryWidth_pos (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ l)
    have hu := sub_nonneg.mpr (dyadic_width_le_center l)
    have hlen : (2 : ℝ) ^ l - boundaryWidth ((2 : ℝ) ^ l) ≤
        (2 : ℝ) ^ l + boundaryWidth ((2 : ℝ) ^ l) := by linarith
    have hcount := card_residue_in_real_interval (B l) 1 0 (by decide) hu hlen (by
      intro n hn
      have hdist := abs_le.mp (Finset.mem_filter.mp hn).2
      exact ⟨by linarith, by linarith, by omega⟩)
    norm_num only [Nat.cast_one, div_one] at hcount
    calc
      _ ≤ 2 * boundaryWidth ((2 : ℝ) ^ l) + 3 := by linarith
      _ ≤ 2 * (4 * P / k) + 3 := by linarith
      _ = _ := by ring
  have hcard : (T.card : ℝ) ≤ ∑ l ∈ J, ((B l).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsubset).trans Finset.card_biUnion_le
  have hJ : J.card = 3 := by simp [J]; omega
  have hsum := Finset.sum_le_sum hBbound
  have hsum' : (∑ l ∈ J, ((B l).card : ℝ)) ≤ 3 * (8 * P / k + 3) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, hJ, Nat.cast_ofNat] using hsum
  change (T.card : ℝ) ≤ _
  calc
    _ ≤ _ := hcard.trans hsum'
    _ = _ := by dsimp [P]; ring

theorem noSplit_transitionPoints_empty : noSplitEvolution.transitionPoints = ∅ := by
  ext n
  simp [transitionPoints, noSplitEvolution]

/-- The unchanged timetable has negligible transfers also in the one-leaf construction. -/
theorem noSplit_transferred_layer_count (k X : ℕ) (hk : 2 ≤ k)
    (hXlo : 2 ^ k ≤ X) (hXhi : X ≤ 2 ^ (k + 1)) :
    (layerResidueCount noSplitEvolution.transferred k X 1 0 : ℝ) ≤
      (24 + 1240 * 244 * (Nat.clog 2 246 + 1) : ℝ) * (2 : ℝ) ^ k / k + 10 := by
  have heq : (Finset.Ico (2 ^ k) X).filter
      (fun n => n ∈ noSplitEvolution.transferred ∧ n % 1 = 0 % 1) =
        ((Finset.Ico (2 ^ k) X).filter
          (fun n => n ∈ noSplitEvolution.boundaryPoints ∧ n % 1 = 0 % 1)) ∪
        ((Finset.Ico (2 ^ k) X).filter
          (fun n => n ∈ noSplitEvolution.heightPoints ∧ n % 1 = 0 % 1)) := by
    ext n
    simp only [transferred, noSplit_transitionPoints_empty, Set.union_empty,
      Finset.mem_filter, Finset.mem_union, Set.mem_union]
    tauto
  have hcard : layerResidueCount noSplitEvolution.transferred k X 1 0 ≤
      layerResidueCount noSplitEvolution.boundaryPoints k X 1 0 +
        layerResidueCount noSplitEvolution.heightPoints k X 1 0 := by
    unfold layerResidueCount
    rw [heq]
    exact Finset.card_union_le _ _
  have hG := noSplit_boundary_layer_count k X hk hXhi
  have hH := height_layer_residue_count_for noSplitEvolution k X 1 0 (by omega)
    (by decide) hXlo hXhi
  simp only [Nat.cast_one, one_mul] at hH
  have hcardR : (layerResidueCount noSplitEvolution.transferred k X 1 0 : ℝ) ≤
      (layerResidueCount noSplitEvolution.boundaryPoints k X 1 0 : ℝ) +
        layerResidueCount noSplitEvolution.heightPoints k X 1 0 := by exact_mod_cast hcard
  calc
    _ ≤ 24 * (2 : ℝ) ^ k / k + 9 +
        ((1240 * 244 * (Nat.clog 2 246 + 1) : ℝ) * (2 : ℝ) ^ k / k + 1) :=
      hcardR.trans (add_le_add hG hH)
    _ = _ := by ring


theorem noSplit_transferred_layer_bound : ∃ C : ℝ, 0 < C ∧
    ∀ k : ℕ, 2 ≤ k → ∀ X : ℕ, 2 ^ k ≤ X → X ≤ 2 ^ (k + 1) →
      (layerResidueCount noSplitEvolution.transferred k X 1 0 : ℝ) ≤ C * (2 : ℝ) ^ k / k := by
  let C : ℝ := 24 + 1240 * 244 * (Nat.clog 2 246 + 1)
  refine ⟨C + 10, by dsimp [C]; positivity, ?_⟩
  intro k hk X hXlo hXhi
  have hkn : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hpow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hkn
  have hten : (10 : ℝ) ≤ 10 * (2 : ℝ) ^ k / k := (le_div_iff₀ hkR).mpr (by linarith)
  calc
    _ ≤ C * (2 : ℝ) ^ k / k + 10 := noSplit_transferred_layer_count k X hk hXlo hXhi
    _ ≤ C * (2 : ℝ) ^ k / k + 10 * (2 : ℝ) ^ k / k := add_le_add le_rfl hten
    _ = _ := by ring

end PhaseGrid
end Erdos197Density

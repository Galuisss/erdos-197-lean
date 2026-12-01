import Erdos197Density.TransferCounts

namespace Erdos197Density
namespace TransferCounts

open Classical PhaseGrid

noncomputable def retainedColor (color : PrincipalColor) : Set ℕ :=
  {n | 1 ≤ n ∧ evolution.nominalColor n = color ∧ n ∉ evolution.transferred}

@[simp] theorem red_zero_eq : evolution.red 0 = retainedColor .red := by
  ext n
  simp [PhaseEvolution.red, retainedColor, PhaseEvolution.liftedPoint, stageBoundary, stageExponent]

@[simp] theorem blue_zero_eq : evolution.blue 0 = retainedColor .blue := by
  ext n
  simp [PhaseEvolution.blue, retainedColor, PhaseEvolution.liftedPoint, stageBoundary, stageExponent]

/-- Removing a finite set increases the discrepancy by at most its size. -/
theorem abs_card_delete_le (N R T : Finset ℕ) (hRN : R ⊆ N) (hcover : N ⊆ R ∪ T) (v : ℝ) :
    |(R.card : ℝ) - v| ≤ |(N.card : ℝ) - v| + T.card := by
  have hle : (R.card : ℝ) ≤ N.card := by exact_mod_cast Finset.card_le_card hRN
  have hsum : (N.card : ℝ) ≤ (R.card : ℝ) + T.card := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hdiff : |(R.card : ℝ) - N.card| ≤ T.card := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  calc
    _ = |((R.card : ℝ) - N.card) + ((N.card : ℝ) - v)| := by congr 1; ring
    _ ≤ |(R.card : ℝ) - N.card| + |(N.card : ℝ) - v| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem retained_layer_discrepancy_le (color : PrincipalColor) (k X d a : ℕ)
    (v : ℝ) :
    |(layerResidueCount (retainedColor color) k X d a : ℝ) - v| ≤
      |((NominalCounts.nominalResiduePrefix k X d a color).card : ℝ) - v| +
        layerResidueCount evolution.transferred k X d a := by
  classical
  let N := NominalCounts.nominalResiduePrefix k X d a color
  let R := (Finset.Ico (2 ^ k) X).filter
    (fun n => n ∈ retainedColor color ∧ n % d = a % d)
  let T := (Finset.Ico (2 ^ k) X).filter
    (fun n => n ∈ evolution.transferred ∧ n % d = a % d)
  have hRN : R ⊆ N := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hn'.1, hn'.2.2, hn'.2.1.2.1⟩
  have hcover : N ⊆ R ∪ T := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hnpos : 1 ≤ n := Nat.one_le_two_pow.trans (Finset.mem_Ico.mp hn'.1).1
    by_cases ht : n ∈ evolution.transferred
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn'.1, ht, hn'.2.1⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn'.1, ⟨hnpos, hn'.2.2, ht⟩, hn'.2.1⟩)
  exact abs_card_delete_le N R T hRN hcover v

noncomputable def retainedConstant : ℝ := 21 * (540 + stageExponent 60) + transferConstant

theorem retainedConstant_pos : 0 < retainedConstant := by
  unfold retainedConstant
  linarith [transferConstant_pos]

theorem eventually_retained_layer_residue_count :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ k ≥ K, ∀ X d a : ℕ, ∀ color : PrincipalColor, Odd d →
      2 ^ k ≤ X → X ≤ 2 ^ (k + 1) →
      |(layerResidueCount (retainedColor color) k X d a : ℝ) -
        ((X : ℝ) - (2 : ℝ) ^ k) / (2 * d)| ≤
          retainedConstant * (2 : ℝ) ^ k / ((d : ℝ) * k) + 70 * k := by
  obtain ⟨K, hKtwo, hK⟩ := eventually_transferred_layer_residue_count
  refine ⟨K, hKtwo, ?_⟩
  intro k hk X d a color hd hXlo hXhi
  have hN := NominalCounts.nominalResiduePrefix_bound_layer_real k X d a color
    (by omega) hd.pos hXlo hXhi
  have hT := hK k hk X d a hd hXlo hXhi
  have hdelete := retained_layer_discrepancy_le color k X d a
    (((X : ℝ) - (2 : ℝ) ^ k) / (2 * d))
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  unfold retainedConstant
  have heq : (21 * (540 + stageExponent 60) + transferConstant) * (2 : ℝ) ^ k / ((d : ℝ) * k) =
      (21 * (540 + stageExponent 60) : ℝ) * (2 : ℝ) ^ k / ((d : ℝ) * k) +
        transferConstant * (2 : ℝ) ^ k / ((d : ℝ) * k) := by ring
  rw [heq]
  linarith

end TransferCounts
end Erdos197Density

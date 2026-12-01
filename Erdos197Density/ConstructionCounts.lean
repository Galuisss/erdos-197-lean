import Erdos197Density.RetainedCounts
import Erdos197Density.DyadicSummation
import Erdos197Density.CountTranslation

namespace Erdos197Density
namespace PhaseGrid

open Classical TransferCounts

/-- Uniform odd-residue counts for either retained principal color. -/
theorem retained_oddResidueEstimate (color : PrincipalColor) : OddResidueEstimate (retainedColor color) := by
  apply DyadicSummation.oddResidueEstimate_of_layer_bound
  obtain ⟨K, _, hK⟩ := eventually_retained_layer_residue_count
  exact ⟨retainedConstant, 70, retainedConstant_pos, by norm_num, K,
    fun k hk Y d a hd hlo hhi => hK k hk Y d a color hd hlo hhi⟩

theorem retained_halfCountEstimate (color : PrincipalColor) : HalfCountEstimate (retainedColor color) := by
  apply DyadicSummation.halfCountEstimate_of_layer_bound
  obtain ⟨K, hKtwo, hK⟩ := eventually_retained_layer_residue_count
  refine ⟨retainedConstant + 70, by linarith [retainedConstant_pos], max K 4, ?_⟩
  intro k hk Y hYlo hYhi
  have hkK : K ≤ k := (le_max_left _ _).trans hk
  have hk4 : 4 ≤ k := (le_max_right _ _).trans hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlocal := hK k hkK Y 1 0 color (by decide) hYlo hYhi
  have hsq := DyadicSummation.square_le_two_pow k hk4
  have hratio : (k : ℝ) ≤ (2 : ℝ) ^ k / k := (le_div_iff₀ hkpos).mpr (by nlinarith)
  simp only [Nat.cast_one, mul_one, one_mul] at hlocal
  have heq : (retainedConstant + 70) * (2 : ℝ) ^ k / k =
      retainedConstant * (2 : ℝ) ^ k / k + 70 * ((2 : ℝ) ^ k / k) := by ring
  rw [heq]
  linarith

theorem transferred_sparseCountEstimate : SparseCountEstimate evolution.transferred := by
  apply DyadicSummation.sparseCountEstimate_of_layer_bound
  obtain ⟨K, hKtwo, hK⟩ := eventually_transferred_layer_residue_count
  refine ⟨transferConstant + 64, by linarith [transferConstant_pos], max K 4, ?_⟩
  intro k hk Y hYlo hYhi
  have hkK : K ≤ k := (le_max_left _ _).trans hk
  have hk4 : 4 ≤ k := (le_max_right _ _).trans hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlocal := hK k hkK Y 1 0 (by decide) hYlo hYhi
  have hsq := DyadicSummation.square_le_two_pow k hk4
  have hratio : (k : ℝ) ≤ (2 : ℝ) ^ k / k := (le_div_iff₀ hkpos).mpr (by nlinarith)
  simp only [Nat.cast_one, one_mul] at hlocal
  have heq : (transferConstant + 64) * (2 : ℝ) ^ k / k =
      transferConstant * (2 : ℝ) ^ k / k + 64 * ((2 : ℝ) ^ k / k) := by ring
  rw [heq]
  linarith

theorem evolution_red_translate (tail : ℕ) :
    evolution.red tail = translateToPositive (retainedColor .red) (stageBoundary tail - 1) := by
  ext n
  have hpoint : n + (stageBoundary tail - 1) = PhaseEvolution.liftedPoint tail n := by
    have hM : 1 ≤ stageBoundary tail := Nat.one_le_two_pow
    unfold PhaseEvolution.liftedPoint
    omega
  simp only [translateToPositive, retainedColor, PhaseEvolution.red, Set.mem_ofPred_eq, hpoint]
  constructor
  · rintro ⟨hn, hc, ht⟩
    exact ⟨hn, by unfold PhaseEvolution.liftedPoint; have : 1 ≤ stageBoundary tail := Nat.one_le_two_pow; omega, hc, ht⟩
  · rintro ⟨hn, _, hc, ht⟩
    exact ⟨hn, hc, ht⟩

theorem evolution_blue_translate (tail : ℕ) :
    evolution.blue tail = translateToPositive (retainedColor .blue) (stageBoundary tail - 1) := by
  ext n
  have hpoint : n + (stageBoundary tail - 1) = PhaseEvolution.liftedPoint tail n := by
    have hM : 1 ≤ stageBoundary tail := Nat.one_le_two_pow
    unfold PhaseEvolution.liftedPoint
    omega
  simp only [translateToPositive, retainedColor, PhaseEvolution.blue, Set.mem_ofPred_eq, hpoint]
  constructor
  · rintro ⟨hn, hc, ht⟩
    exact ⟨hn, by unfold PhaseEvolution.liftedPoint; have : 1 ≤ stageBoundary tail := Nat.one_le_two_pow; omega, hc, ht⟩
  · rintro ⟨hn, _, hc, ht⟩
    exact ⟨hn, hc, ht⟩

theorem evolution_exceptional_translate (tail : ℕ) :
    evolution.exceptional tail = translateToPositive evolution.transferred (stageBoundary tail - 1) := by
  ext n
  have hpoint : n + (stageBoundary tail - 1) = PhaseEvolution.liftedPoint tail n := by
    have hM : 1 ≤ stageBoundary tail := Nat.one_le_two_pow
    unfold PhaseEvolution.liftedPoint
    omega
  simp only [translateToPositive, PhaseEvolution.exceptional, Set.mem_ofPred_eq, hpoint]

/-- The five quantitative counting conclusions hold for every fixed tail. -/
theorem evolution_count_estimates (tail : ℕ) :
    HalfCountEstimate (evolution.red tail) ∧ HalfCountEstimate (evolution.blue tail) ∧
      SparseCountEstimate (evolution.exceptional tail) ∧
        OddResidueEstimate (evolution.red tail) ∧ OddResidueEstimate (evolution.blue tail) := by
  rw [evolution_red_translate, evolution_blue_translate, evolution_exceptional_translate]
  exact ⟨(retained_halfCountEstimate .red).translate _,
    (retained_halfCountEstimate .blue).translate _, transferred_sparseCountEstimate.translate _,
    (retained_oddResidueEstimate .red).translate _, (retained_oddResidueEstimate .blue).translate _⟩

end PhaseGrid
end Erdos197Density

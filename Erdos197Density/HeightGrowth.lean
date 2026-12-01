import Erdos197Density.HeightStages
import Erdos197Density.ConstructionBasic

namespace Erdos197Density

open Filter
open scoped BigOperators

theorem heightModulus_eq_clog (j : ℕ) :
    heightModulus j = 2 ^ Nat.clog 2 (j * Nat.clog 2 (j + 1)) := by
  unfold heightModulus
  have hinner : ⌈Real.logb 2 (j + 1)⌉₊ = Nat.clog 2 (j + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      Real.natCeil_logb_natCast 2 (j + 1)
  rw [hinner]
  have hcast : (j : ℝ) * Nat.clog 2 (j + 1) = ((j * Nat.clog 2 (j + 1) : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  congr 1
  simpa only [Nat.cast_ofNat] using Real.natCeil_logb_natCast 2 (j * Nat.clog 2 (j + 1))

private theorem pow_clog_two_le {n : ℕ} (hn : 0 < n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  by_cases hn1 : n = 1
  · subst n
    norm_num
  · have h : 1 < n := by omega
    have hc := Nat.clog_pos (by decide : 1 < 2) h
    have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    rw [(Nat.succ_pred_eq_of_pos hc).symm, pow_succ]
    omega

theorem heightModulus_pow_bound (k : ℕ) :
    heightModulus (2 ^ k) ≤ 2 * 2 ^ k * (k + 1) := by
  rw [heightModulus_eq_clog]
  have hpowpos : 0 < 2 ^ k := by positivity
  have hclogpos : 0 < Nat.clog 2 (2 ^ k + 1) :=
    Nat.clog_pos (by decide) (by omega)
  have hclog : Nat.clog 2 (2 ^ k + 1) ≤ k + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    omega
  have harg : 0 < 2 ^ k * Nat.clog 2 (2 ^ k + 1) := by positivity
  exact (pow_clog_two_le harg).trans (by nlinarith)

/-- The reciprocal moduli have divergent total mass. -/
theorem not_summable_heightModulus : ¬ Summable (fun j : ℕ => 1 / (heightModulus j : ℝ)) := by
  intro hsum
  have hmono : ∀ ⦃i j : ℕ⦄, 0 < i → i ≤ j →
      1 / (heightModulus j : ℝ) ≤ 1 / (heightModulus i : ℝ) := by
    intro i j hi hij
    apply one_div_le_one_div_of_le (by exact_mod_cast heightModulus_pos i)
    exact_mod_cast Nat.le_of_dvd (heightModulus_pos j) (heightModulus_dvd hi hij)
  have hcond := (summable_condensed_iff_of_nonneg
    (fun j => by positivity : ∀ j : ℕ, 0 ≤ 1 / (heightModulus j : ℝ)) hmono).mpr hsum
  have htwice := hcond.mul_left 2
  have hharm : Summable (fun k : ℕ => (1 : ℝ) / (k + 1)) := by
    apply Summable.of_nonneg_of_le (fun k => by positivity) ?_ htwice
    intro k
    have hq : (0 : ℝ) < heightModulus (2 ^ k) := by
      exact_mod_cast heightModulus_pos (2 ^ k)
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hbound : (heightModulus (2 ^ k) : ℝ) ≤ 2 * (2 : ℝ) ^ k * (k + 1) := by
      exact_mod_cast heightModulus_pow_bound k
    simp only [mul_one_div]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hq).mpr
    have hdiv := (div_le_iff₀ hk).mpr hbound
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add, Nat.cast_one] using hharm

theorem heightIncreaseCount_tendsto (color : PrincipalColor) :
    Tendsto (heightIncreaseCount color) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro N
  refine ⟨120 * N, ?_⟩
  intro s hs
  cases color <;> simp only [heightIncreaseCount] <;> omega

theorem heightAtStage_tendsto (color : PrincipalColor) :
    Tendsto (heightAtStage color) atTop atTop := by
  have hnot : ¬ Summable (fun j : ℕ => 1 / (heightModulus (j + 1) : ℝ)) := by
    intro h
    exact not_summable_heightModulus ((summable_nat_add_iff 1).mp h)
  have hsum := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun j => by positivity : ∀ j : ℕ, 0 ≤ 1 / (heightModulus (j + 1) : ℝ))).mp hnot
  have heq : ∀ n, (∑ j ∈ Finset.Icc 1 n, 1 / (heightModulus j : ℝ)) =
      ∑ i ∈ Finset.range n, 1 / (heightModulus (i + 1) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
  have hsum' : Tendsto (fun n => ∑ j ∈ Finset.Icc 1 n,
      1 / (heightModulus j : ℝ)) atTop atTop := by
    simpa only [heq] using hsum
  exact hsum'.comp (heightIncreaseCount_tendsto color)

theorem stageLength_ge (s : ℕ) : 1000 ≤ stageLength s := by
  unfold stageLength
  omega

theorem stageExponent_strictMono : StrictMono stageExponent := by
  apply strictMono_nat_of_lt_succ
  intro s
  have := stageLength_ge s
  rw [stageExponent]
  omega

theorem layerStage_upper (k : ℕ) : k < stageExponent (layerStage k + 1) := by
  change sInf {s : ℕ | k < stageExponent (s + 1)} ∈
    {s : ℕ | k < stageExponent (s + 1)}
  apply Nat.sInf_mem
  refine ⟨k, ?_⟩
  have h := stageExponent_strictMono.le_apply (x := k + 1)
  change k < stageExponent (k + 1)
  omega

theorem layerStage_tendsto : Tendsto layerStage atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro N
  refine ⟨stageExponent N, ?_⟩
  intro k hk
  by_contra h
  have hindex : layerStage k + 1 ≤ N := by omega
  have hbound := stageExponent_strictMono.monotone hindex
  have := layerStage_upper k
  omega

theorem layerStage_zero : layerStage 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  change sInf {s : ℕ | 0 < stageExponent (s + 1)} ≤ 0
  apply Nat.sInf_le
  have h := stageExponent_strictMono.le_apply (x := 1)
  change 0 < stageExponent (0 + 1)
  exact lt_of_lt_of_le (by decide : 0 < 1) h

theorem layerStage_lower (k : ℕ) : stageExponent (layerStage k) ≤ k := by
  by_cases hz : layerStage k = 0
  · simp [hz, stageExponent]
  · by_contra h
    have hmember : layerStage k - 1 ∈ {s : ℕ | k < stageExponent (s + 1)} := by
      have hidx : layerStage k - 1 + 1 = layerStage k := by omega
      simpa only [Set.mem_ofPred_eq, hidx] using (lt_of_not_ge h)
    have hmin := Nat.sInf_le hmember
    change layerStage k ≤ layerStage k - 1 at hmin
    omega

namespace PhaseEvolution

theorem point_stage_lower {n s : ℕ} (hn : n ≠ 0) (hs : s ≤ layerStage (layer n)) :
    stageBoundary s ≤ n := by
  have hstage := stageExponent_strictMono.monotone hs
  have hk := layerStage_lower (layer n)
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (hstage.trans hk)
  exact hpow.trans (Nat.pow_log_le_self 2 hn)

theorem layer_tendsto : Tendsto layer atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro N
  refine ⟨2 ^ N, ?_⟩
  intro n hn
  have hpowpos : (0 : ℕ) < 2 ^ N := by positivity
  apply (Nat.le_log_iff_pow_le (by decide) (by omega : n ≠ 0)).mpr
  exact hn

theorem principalKey_finite_predecessors (S : Set ℕ) (color : PrincipalColor) (x : ℕ) :
    (keyPredecessors S (principalKey color) x).Finite := by
  exact movingHeightKey_finite_predecessors S
    (fun n => heightAtStage color (layerStage (layer n)))
    ((heightAtStage_tendsto color).comp (layerStage_tendsto.comp layer_tendsto)) x

end PhaseEvolution

end Erdos197Density

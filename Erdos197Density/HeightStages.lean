import Erdos197Density.HeightTransfer
import Erdos197Density.Construction

namespace Erdos197Density

theorem heightModulus_pos (j : ℕ) : 0 < heightModulus j := by
  unfold heightModulus
  positivity

theorem heightModulus_dvd {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    heightModulus i ∣ heightModulus j := by
  unfold heightModulus
  apply Nat.pow_dvd_pow
  apply Nat.ceil_mono
  have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hjR : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hlogi : 0 < Real.logb 2 (i + 1) := Real.logb_pos (by norm_num) (by linarith)
  have hceili : 0 < ⌈Real.logb 2 (i + 1)⌉₊ := Nat.ceil_pos.mpr hlogi
  have hlog : Real.logb 2 (i + 1) ≤ Real.logb 2 (j + 1) :=
    (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr (by linarith)
  have hceil := Nat.ceil_mono hlog
  have hinput : (i : ℝ) * ⌈Real.logb 2 (i + 1)⌉₊ ≤
      (j : ℝ) * ⌈Real.logb 2 (j + 1)⌉₊ := by
    gcongr
  have hinputpos : (0 : ℝ) < (i : ℝ) * ⌈Real.logb 2 (i + 1)⌉₊ := by positivity
  exact (Real.logb_le_logb (by norm_num) hinputpos (hinputpos.trans_le hinput)).mpr hinput

/-- Any earlier height is an integral multiple of the current reciprocal modulus. -/
theorem heightAtStage_grid_integral (color : PrincipalColor) (s j : ℕ)
    (hcount : heightIncreaseCount color s ≤ j) :
    ∃ m : ℤ, (heightModulus j : ℝ) * heightAtStage color s = m := by
  classical
  refine ⟨∑ i ∈ Finset.Icc 1 (heightIncreaseCount color s),
    (heightModulus j / heightModulus i : ℕ), ?_⟩
  rw [heightAtStage, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_Icc.mp hi
  have hdvd := heightModulus_dvd hi'.1 (hi'.2.trans hcount)
  have hpos : (heightModulus i : ℝ) ≠ 0 := by
    exact_mod_cast (heightModulus_pos i).ne'
  rw [Int.cast_natCast, Nat.cast_div hdvd hpos]
  ring

theorem heightIncreaseCount_step {color : PrincipalColor} {s : ℕ}
    (hs : stageOperation s = some (.increaseHeight color)) :
    heightIncreaseCount color s = heightIncreaseCount color (s - 1) + 1 := by
  cases color <;> unfold stageOperation at hs <;> split_ifs at hs <;>
    simp_all [heightIncreaseCount] <;> omega

theorem heightAtStage_step {color : PrincipalColor} {s : ℕ}
    (hs : stageOperation s = some (.increaseHeight color)) :
    heightAtStage color s = heightAtStage color (s - 1) +
      1 / (heightModulus (heightIncreaseCount color s) : ℝ) := by
  have hstep := heightIncreaseCount_step hs
  unfold heightAtStage
  rw [hstep, Finset.sum_Icc_succ_top (by omega)]

namespace PhaseEvolution

/-- Every actual height operation changes exactly one power-of-two residue class. -/
theorem changingAddress_single_residue {color : PrincipalColor} {s : ℕ}
    (hs : stageOperation s = some (.increaseHeight color)) :
    ∃ r : ℕ, r < heightModulus (heightIncreaseCount color s) ∧ ∀ n : ℕ,
      (changingAddress color s n ↔
        n % heightModulus (heightIncreaseCount color s) = r) := by
  have hstep := heightIncreaseCount_step hs
  obtain ⟨m, hm⟩ := heightAtStage_grid_integral color (s - 1)
    (heightIncreaseCount color s) (by omega)
  let k := ⌈Real.logb 2 ((heightIncreaseCount color s : ℝ) *
    ⌈Real.logb 2 (heightIncreaseCount color s + 1)⌉₊)⌉₊
  have hq : heightModulus (heightIncreaseCount color s) = 2 ^ k := rfl
  have hm' : (2 : ℝ) ^ k * heightAtStage color (s - 1) = m := by
    rw [hq, Nat.cast_pow, Nat.cast_ofNat] at hm
    exact hm
  obtain ⟨r, hr, hres⟩ := height_step_single_residue k (heightAtStage color (s - 1)) ⟨m, hm'⟩
  refine ⟨r, by simpa [hq] using hr, ?_⟩
  intro n
  unfold changingAddress
  rw [heightAtStage_step hs, hq, Nat.cast_pow, Nat.cast_ofNat]
  exact hres n

end PhaseEvolution
end Erdos197Density

import Erdos197Density.StageScales
import Erdos197Density.GridConstruction

namespace Erdos197Density

theorem stageLength_mono : Monotone stageLength := by
  intro s t hst
  rw [stageLength_eq_clog, stageLength_eq_clog]
  apply Nat.add_le_add_left
  apply Nat.clog_mono_right
  exact Nat.pow_le_pow_left (by omega : s + 2 ≤ t + 2) 240

theorem stageLength_short_shift {s t : ℕ} (hst : t ≤ s + 120) :
    stageLength t ≤ 3 * stageLength s := by
  have hinput : t + 2 ≤ (s + 2) * 2 ^ 6 := by omega
  have hclog : Nat.clog 2 ((t + 2) ^ 240) ≤ Nat.clog 2 ((s + 2) ^ 240) + 1440 := by
    apply Nat.clog_le_of_le_pow
    calc
      (t + 2) ^ 240 ≤ ((s + 2) * 2 ^ 6) ^ 240 := Nat.pow_le_pow_left hinput 240
      _ = (s + 2) ^ 240 * 2 ^ 1440 := by rw [mul_pow, ← pow_mul]
      _ ≤ 2 ^ Nat.clog 2 ((s + 2) ^ 240) * 2 ^ 1440 :=
        Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) _)
      _ = 2 ^ (Nat.clog 2 ((s + 2) ^ 240) + 1440) := (pow_add _ _ _).symm
  rw [stageLength_eq_clog, stageLength_eq_clog]
  omega

theorem stageExponent_add_le (s n B : ℕ) (hB : ∀ i < n, stageLength (s + i) ≤ B) :
    stageExponent (s + n) ≤ stageExponent s + n * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun i hi => hB i (by omega))
    have hn := hB n (by omega)
    rw [show s + (n + 1) = (s + n) + 1 by omega, stageExponent]
    nlinarith

theorem stageExponent_add_ge (s n : ℕ) :
    stageExponent s + n * stageLength s ≤ stageExponent (s + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlen := stageLength_mono (by omega : s ≤ s + n)
    rw [show s + (n + 1) = (s + n) + 1 by omega, stageExponent]
    nlinarith

theorem stageLength_clog_bounds (s : ℕ) :
    Nat.clog 2 (s + 2) ≤ stageLength s ∧
      stageLength s ≤ 1240 * Nat.clog 2 (s + 2) := by
  have hpower : s + 2 ≤ (s + 2) ^ 240 := by
    exact Nat.le_self_pow (by decide : 240 ≠ 0) (s + 2)
  have hlo := Nat.clog_mono_right 2 hpower
  have hhi : Nat.clog 2 ((s + 2) ^ 240) ≤ 240 * Nat.clog 2 (s + 2) := by
    apply Nat.clog_le_of_le_pow
    calc
      (s + 2) ^ 240 ≤ (2 ^ Nat.clog 2 (s + 2)) ^ 240 :=
        Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) 240
      _ = 2 ^ (240 * Nat.clog 2 (s + 2)) := by rw [← pow_mul]; congr 1; omega
  have hpos := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < s + 2)
  rw [stageLength_eq_clog]
  omega

theorem stageExponent_clog_upper (s : ℕ) :
    stageExponent s ≤ 1240 * s * Nat.clog 2 (s + 2) := by
  have h := stageExponent_add_le 0 s (stageLength s) (by
    intro i hi
    exact stageLength_mono (by omega))
  have hs := (stageLength_clog_bounds s).2
  simp only [zero_add, stageExponent] at h
  nlinarith

theorem stageExponent_clog_lower (s : ℕ) :
    (s / 2) * Nat.clog 2 (s / 2 + 2) ≤ stageExponent s := by
  have h := stageExponent_add_ge (s / 2) (s - s / 2)
  rw [Nat.add_sub_of_le (by omega : s / 2 ≤ s)] at h
  have hlen := (stageLength_clog_bounds (s / 2)).1
  have hcount : s / 2 ≤ s - s / 2 := by omega
  calc
    (s / 2) * Nat.clog 2 (s / 2 + 2) ≤ (s / 2) * stageLength (s / 2) := Nat.mul_le_mul_left _ hlen
    _ ≤ (s - s / 2) * stageLength (s / 2) := Nat.mul_le_mul_right _ hcount
    _ ≤ stageExponent s := by omega

theorem clog_mul_le_add (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  apply Nat.clog_le_of_le_pow
  calc
    a * b ≤ 2 ^ Nat.clog 2 a * 2 ^ Nat.clog 2 b :=
      Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
    _ = 2 ^ (Nat.clog 2 a + Nat.clog 2 b) := (pow_add _ _ _).symm

theorem pow_clog_le_double {n : ℕ} (hn : 0 < n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  by_cases hn1 : n = 1
  · subst n
    norm_num
  · have hn' : 1 < n := by omega
    have hc := Nat.clog_pos (by decide : 1 < 2) hn'
    have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn'
    rw [(Nat.succ_pred_eq_of_pos hc).symm, pow_succ]
    omega

theorem heightModulus_clog_bounds {j : ℕ} (hj : 1 ≤ j) :
    j * Nat.clog 2 (j + 1) ≤ heightModulus j ∧
      heightModulus j ≤ 2 * j * Nat.clog 2 (j + 1) := by
  rw [heightModulus_eq_clog]
  have hc := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < j + 1)
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  simpa only [mul_assoc] using pow_clog_le_double (by positivity : 0 < j * Nat.clog 2 (j + 1))

theorem heightIncreaseCount_bounds (color : PrincipalColor) (s : ℕ) :
    120 * heightIncreaseCount color s ≤ s + 60 ∧ s < 120 * heightIncreaseCount color s + 120 := by
  cases color <;> simp only [heightIncreaseCount] <;> omega

/-- A nearby height operation has modulus at least a fixed multiple of the current layer. -/
theorem layer_le_heightModulus (R k s : ℕ) (color : PrincipalColor)
    (hs : stageOperation s = some (.increaseHeight color)) (hnear : layerStage k ≤ s + R) :
    k ≤ (1240 * (R + 241) * (Nat.clog 2 (R + 243) + 1)) *
      heightModulus (heightIncreaseCount color s) := by
  let j := heightIncreaseCount color s
  let A := R + 241
  let S := layerStage k
  have hj : 1 ≤ j := by have h := heightIncreaseCount_step hs; omega
  have hsbound := (heightIncreaseCount_bounds color s).2
  have hS : S + 1 ≤ A * j := by
    have hmul : R + 121 ≤ (R + 121) * j := Nat.le_mul_of_pos_right _ hj
    dsimp [A, S]
    nlinarith
  have hSinput : S + 3 ≤ (j + 1) * (A + 2) := by
    dsimp [A] at hS ⊢
    nlinarith
  have hclog := (Nat.clog_mono_right 2 hSinput).trans (clog_mul_le_add (j + 1) (A + 2))
  have hjlog : 1 ≤ Nat.clog 2 (j + 1) := Nat.clog_pos (by decide) (by omega)
  have hclog' : Nat.clog 2 (S + 3) ≤
      (Nat.clog 2 (A + 2) + 1) * Nat.clog 2 (j + 1) := by
    have hmul := Nat.mul_le_mul_left (Nat.clog 2 (A + 2)) hjlog
    nlinarith
  have hexp := stageExponent_clog_upper (S + 1)
  have hk := layerStage_upper k
  have hq := (heightModulus_clog_bounds hj).1
  have hprod := Nat.mul_le_mul hS hclog'
  have hbound : stageExponent (S + 1) ≤
      (1240 * A * (Nat.clog 2 (A + 2) + 1)) * heightModulus j := by
    calc
      stageExponent (S + 1) ≤ 1240 * (S + 1) * Nat.clog 2 (S + 3) := by simpa only [Nat.add_assoc] using hexp
      _ ≤ 1240 * (A * j) * ((Nat.clog 2 (A + 2) + 1) * Nat.clog 2 (j + 1)) := by nlinarith
      _ = (1240 * A * (Nat.clog 2 (A + 2) + 1)) * (j * Nat.clog 2 (j + 1)) := by ring
      _ ≤ (1240 * A * (Nat.clog 2 (A + 2) + 1)) * heightModulus j := Nat.mul_le_mul_left _ hq
  have hk' : k ≤ stageExponent (S + 1) := hk.le
  exact hk'.trans hbound

/-- Beyond the initial fixed stages, nearby height moduli are at most twice the layer. -/
theorem heightModulus_le_layer (R k s : ℕ) (color : PrincipalColor)
    (hs : stageOperation s = some (.increaseHeight color))
    (hnear : s ≤ layerStage k + R) (hlarge : R + 240 ≤ layerStage k) :
    heightModulus (heightIncreaseCount color s) ≤ 2 * k := by
  let j := heightIncreaseCount color s
  let S := layerStage k
  have hj : 1 ≤ j := by have h := heightIncreaseCount_step hs; omega
  have hsbound := (heightIncreaseCount_bounds color s).1
  have hjS : j ≤ S / 2 := by dsimp [S]; omega
  have hclog : Nat.clog 2 (j + 1) ≤ Nat.clog 2 (S / 2 + 2) := Nat.clog_mono_right 2 (by omega)
  have hq := (heightModulus_clog_bounds hj).2
  have hexp := stageExponent_clog_lower S
  have hk := layerStage_lower k
  have hprod := Nat.mul_le_mul hjS hclog
  nlinarith

theorem nearby_heightModulus_comparable (R : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ s : ℕ, ∀ color : PrincipalColor,
      stageOperation s = some (.increaseHeight color) →
      s ≤ layerStage k + R → layerStage k ≤ s + R →
      k ≤ (1240 * (R + 241) * (Nat.clog 2 (R + 243) + 1)) *
        heightModulus (heightIncreaseCount color s) ∧
      heightModulus (heightIncreaseCount color s) ≤ 2 * k := by
  filter_upwards [layerStage_tendsto.eventually_ge_atTop (R + 240)] with k hk
  intro s color hs hlo hhi
  exact ⟨layer_le_heightModulus R k s color hs hhi,
    heightModulus_le_layer R k s color hs hlo hk⟩

theorem layerStage_eq_from_bounds {s k : ℕ}
    (hlo : stageExponent s ≤ k) (hhi : k < stageExponent (s + 1)) : layerStage k = s := by
  have hlower := layerStage_lower k
  have hupper := layerStage_upper k
  apply le_antisymm
  · by_contra h
    have hs : s + 1 ≤ layerStage k := by omega
    have hmono := stageExponent_strictMono.monotone hs
    omega
  · by_contra h
    have hs : layerStage k + 1 ≤ s := by omega
    have hmono := stageExponent_strictMono.monotone hs
    omega

theorem stageOperation_split (b : ℕ) : stageOperation (60 * b + 20) = some .split := by
  simp [stageOperation]

theorem split_stage_half {b k : ℕ}
    (hlo : stageExponent (60 * b + 20) ≤ k)
    (hhi : k < stageExponent (60 * b + 20) + stageLength (60 * b + 20) / 2) :
    splitAtLayer k := by
  have hstage : layerStage k = 60 * b + 20 := by
    apply layerStage_eq_from_bounds hlo
    rw [stageExponent]
    omega
  simp only [splitAtLayer, hstage, stageOperation_split, true_and]
  exact hhi

namespace PhaseGrid

theorem completedSplits_block_gain (b : ℕ) :
    completedSplits (stageExponent (60 * b)) + stageLength (60 * b + 20) / 2 ≤
      completedSplits (stageExponent (60 * (b + 1))) := by
  classical
  let A := (Finset.range (stageExponent (60 * b))).filter splitAtLayer
  let J := Finset.Ico (stageExponent (60 * b + 20))
    (stageExponent (60 * b + 20) + stageLength (60 * b + 20) / 2)
  have hstage0 : stageExponent (60 * b) ≤ stageExponent (60 * b + 20) :=
    stageExponent_strictMono.monotone (by omega)
  have hstage1 : stageExponent (60 * b + 20 + 1) ≤ stageExponent (60 * (b + 1)) :=
    stageExponent_strictMono.monotone (by omega)
  have hblock : stageExponent (60 * b) ≤ stageExponent (60 * (b + 1)) :=
    stageExponent_strictMono.monotone (by omega)
  have hdisj : Disjoint A J := by
    apply Finset.disjoint_left.mpr
    intro k hkA hkJ
    have hk0 := Finset.mem_range.mp (Finset.mem_filter.mp hkA).1
    have hk1 := (Finset.mem_Ico.mp hkJ).1
    omega
  have hsubset : A ∪ J ⊆ (Finset.range (stageExponent (60 * (b + 1)))).filter splitAtLayer := by
    intro k hk
    rcases Finset.mem_union.mp hk with hkA | hkJ
    · have hkA' := Finset.mem_filter.mp hkA
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_, hkA'.2⟩
      have hk0 := Finset.mem_range.mp hkA'.1
      omega
    · have hkJ' := Finset.mem_Ico.mp hkJ
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_, split_stage_half hkJ'.1 hkJ'.2⟩
      rw [stageExponent] at hstage1
      omega
  have hcard := Finset.card_le_card hsubset
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  have hJ : J.card = stageLength (60 * b + 20) / 2 := by simp [J, Nat.card_Ico]
  rw [hJ] at hcard
  exact hcard

theorem exponent_block_gain (b : ℕ) :
    stageExponent (60 * (b + 2)) ≤ stageExponent (60 * (b + 1)) +
      540 * (stageLength (60 * b + 20) / 2) := by
  have hle : stageExponent (60 * (b + 2)) ≤ stageExponent (60 * (b + 1)) +
      60 * (3 * stageLength (60 * b + 20)) := by
    have h := stageExponent_add_le (60 * (b + 1)) 60
      (3 * stageLength (60 * b + 20)) (by
        intro i hi
        apply stageLength_short_shift
        omega)
    convert h using 1
  have hlen := stageLength_ge (60 * b + 20)
  have hhalf : stageLength (60 * b + 20) ≤ 3 * (stageLength (60 * b + 20) / 2) := by omega
  nlinarith

theorem exponent_bound_by_block_splits (b : ℕ) :
    stageExponent (60 * (b + 1)) ≤ 540 * completedSplits (stageExponent (60 * b)) +
      stageExponent 60 := by
  induction b with
  | zero => simp [stageExponent, completedSplits]
  | succ b ih =>
    have hg := exponent_block_gain b
    have hs := completedSplits_block_gain b
    nlinarith

/-- The actual grid has linearly many leaves in the layer index. -/
theorem layer_le_grid_count (k : ℕ) :
    k ≤ (540 + stageExponent 60) * (evolution.phases k).card := by
  let s := layerStage k
  let b := s / 60
  have hs : s + 1 ≤ 60 * (b + 1) := by dsimp [b]; omega
  have hkhi := layerStage_upper k
  have hexp := stageExponent_strictMono.monotone hs
  have hsplit := exponent_bound_by_block_splits b
  have hblo : 60 * b ≤ s := by dsimp [b]; omega
  have hstage := stageExponent_strictMono.monotone hblo
  have hklo := layerStage_lower k
  have hcounts : completedSplits (stageExponent (60 * b)) ≤ completedSplits k :=
    completedSplits_monotone (hstage.trans hklo)
  rw [evolution_phases_card]
  nlinarith

theorem grid_count_le_layer (k : ℕ) : (evolution.phases k).card ≤ 2 * k + 1 := by
  classical
  rw [evolution_phases_card]
  have h : completedSplits k ≤ k :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range k)
  omega

end PhaseGrid
end Erdos197Density

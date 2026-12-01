import Erdos197Density.HeightCounts
import Erdos197Density.TransitionUpper

namespace Erdos197Density
namespace TransferCounts

open Classical
open PhaseGrid

theorem layerResidueCount_mono {S T : Set ℕ} (hST : S ⊆ T) (k X d a : ℕ) :
    layerResidueCount S k X d a ≤ layerResidueCount T k X d a := by
  apply Finset.card_le_card
  intro n hn
  have hn' := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hn'.1, hST hn'.2.1, hn'.2.2⟩

theorem layerResidueCount_union_le (S T : Set ℕ) (k X d a : ℕ) :
    layerResidueCount (S ∪ T) k X d a ≤ layerResidueCount S k X d a + layerResidueCount T k X d a := by
  classical
  unfold layerResidueCount
  simp only [Set.mem_union, or_and_right, Finset.filter_or]
  exact Finset.card_union_le _ _

theorem split_middle_width (n : ℕ) :
    (splitCuts n).2 - (splitCuts n).1 ≤ 6 / ((PhaseGrid.splitPhases n).card : ℚ) := by
  let C := PhaseGrid.Cursor.sequence n
  let M := PhaseGrid.Mesh.sequence C.round
  let p := M.parentAt ⟨C.offset, C.bound⟩
  have hmem := C.parent_mem_leaves
  have hlen := C.leaves_length_bounds hmem
  have hcuts := M.nextCuts_valid p (M.parentAt_mem _)
  change (M.nextCuts p).2 - (M.nextCuts p).1 ≤ 6 / (C.phases.card : ℚ)
  linarith [hlen.2, hcuts.1, hcuts.2.2.1]

theorem evolution_middle_width (k : ℕ) (hk : 0 < k) :
    ((PhaseGrid.splitCuts (PhaseGrid.completedSplits k)).2 : ℝ) -
      (PhaseGrid.splitCuts (PhaseGrid.completedSplits k)).1 ≤
        (6 * (540 + stageExponent 60) : ℝ) / k := by
  have hQ := split_middle_width (PhaseGrid.completedSplits k)
  have hR := (Rat.cast_le (K := ℝ)).mpr hQ
  push_cast at hR
  have hscale : (k : ℝ) ≤ (540 + stageExponent 60 : ℝ) * (PhaseGrid.evolution.phases k).card := by
    exact_mod_cast PhaseGrid.layer_le_grid_count k
  have hm : (0 : ℝ) < (PhaseGrid.evolution.phases k).card := by
    have hc := PhaseGrid.evolution_phases_card k
    exact_mod_cast (by omega : 0 < (PhaseGrid.evolution.phases k).card)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hfrac : 6 / ((PhaseGrid.evolution.phases k).card : ℝ) ≤
      (6 * (540 + stageExponent 60) : ℝ) / k := by
    apply (div_le_div_iff₀ hm hkR).mpr
    nlinarith
  exact hR.trans hfrac

theorem boundaryWidth_dyadic_le_div (k : ℕ) (hk : 0 < k) :
    boundaryWidth ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k / k := by
  have hden : k ≤ (k + 1) ^ 100 := (Nat.le_succ k).trans (Nat.le_self_pow (by decide) (k + 1))
  have hdenR' : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 100 := by exact_mod_cast hden
  have hdenR : (k : ℝ) ≤ (1 + (k : ℝ)) ^ 100 := by simpa only [add_comm] using hdenR'
  rw [boundaryWidth_dyadic]
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hk) hdenR

theorem transition_layer_residue_count (k X d a : ℕ) (hk : 0 < k) (hd : 0 < d)
    (hXhi : X ≤ 2 ^ (k + 1)) :
    (layerResidueCount PhaseGrid.evolution.transitionPoints k X d a : ℝ) ≤
      (6 * (540 + stageExponent 60) + 2 : ℝ) * (2 : ℝ) ^ k / ((d : ℝ) * k) + 3 := by
  let P : ℝ := 2 ^ k
  let W := boundaryWidth P
  let cuts := PhaseGrid.splitCuts (PhaseGrid.completedSplits k)
  let u := P * (cuts.1 : ℝ) - W
  let v := P * (cuts.2 : ℝ) + W
  let T := (Finset.Ico (2 ^ k) X).filter
    (fun n => n ∈ PhaseGrid.evolution.transitionPoints ∧ n % d = a % d)
  have hP : 0 < P := by dsimp [P]; positivity
  have hW : 0 < W := boundaryWidth_pos (one_le_pow₀ (by norm_num))
  have hWle : W ≤ P := PhaseEvolution.boundaryWidth_le_self (one_le_pow₀ (by norm_num))
  have hcutmem : cuts.1 ∈ PhaseGrid.splitPhases (PhaseGrid.completedSplits k + 1) := by
    rw [PhaseGrid.splitPhases_succ]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hleftQ := (PhaseGrid.splitPhases_dyadic (PhaseGrid.completedSplits k + 1) cuts.1 hcutmem).1
  have hleft : (1 : ℝ) ≤ cuts.1 := by
    simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hleftQ
  have hcutLt : (cuts.1 : ℝ) < cuts.2 := (Rat.cast_lt (K := ℝ)).mpr (PhaseGrid.splitCuts_lt _)
  have hu : 0 ≤ u := by dsimp [u]; nlinarith
  have huv : u ≤ v := by dsimp [u, v]; nlinarith
  have hT : ∀ n ∈ T, u ≤ (n : ℝ) ∧ (n : ℝ) ≤ v ∧ n % d = a % d := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hnb := Finset.mem_Ico.mp hn'.1
    have hnLayer : PhaseEvolution.layer n = k :=
      Nat.log_eq_of_pow_le_of_lt_pow hnb.1 (hnb.2.trans_le hXhi)
    obtain ⟨l, b, c, hchild, hlo, hhi, hleft, hright⟩ := hn'.2.1
    have hnLayer' : PhaseEvolution.layer n = l := Nat.log_eq_of_pow_le_of_lt_pow hlo hhi
    have hlk : l = k := hnLayer'.symm.trans hnLayer
    rw [hlk] at hchild hleft hright
    have hsplit : splitAtLayer k := by
      by_contra hsplit
      simp [PhaseGrid.evolution, hsplit] at hchild
    have hpair : cuts = (b, c) := Option.some.inj
      (by simpa only [PhaseGrid.evolution, ite_eq_left hsplit] using hchild)
    refine ⟨?_, ?_, hn'.2.2⟩
    · change P * (cuts.1 : ℝ) - W ≤ n
      simpa only [hpair] using hleft
    · change (n : ℝ) ≤ P * (cuts.2 : ℝ) + W
      simpa only [hpair] using hright
  have hcount := card_residue_in_real_interval T d a hd hu huv hT
  have hwidth := evolution_middle_width k hk
  have hWsmall := boundaryWidth_dyadic_le_div k hk
  have hlength : v - u ≤ (6 * (540 + stageExponent 60) + 2 : ℝ) * P / k := by
    have hm := mul_le_mul_of_nonneg_left hwidth hP.le
    dsimp [v, u]
    have heq : (6 * (540 + stageExponent 60) + 2 : ℝ) * P / k =
        P * ((6 * (540 + stageExponent 60) : ℝ) / k) + 2 * (P / k) := by ring
    rw [heq]
    nlinarith
  have hdiv := div_le_div_of_nonneg_right hlength (show (0 : ℝ) ≤ d from Nat.cast_nonneg d)
  have heq : ((6 * (540 + stageExponent 60) + 2 : ℝ) * P / k) / d =
      (6 * (540 + stageExponent 60) + 2 : ℝ) * P / ((d : ℝ) * k) := by ring
  rw [heq] at hdiv
  change (T.card : ℝ) ≤ _
  linarith

theorem boundaryWidth_dyadic_mul_layer_le_div (k : ℕ) (hk : 0 < k) :
    (k : ℝ) * boundaryWidth ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hden : (k : ℝ) ^ 2 ≤ (1 + (k : ℝ)) ^ 100 := by
    calc
      (k : ℝ) ^ 2 ≤ (1 + (k : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
      _ ≤ (1 + (k : ℝ)) ^ 100 := pow_le_pow_right₀ (by linarith) (by decide)
  rw [boundaryWidth_dyadic, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) hkR).mpr
  have hm := mul_le_mul_of_nonneg_left hden (show (0 : ℝ) ≤ 2 ^ k by positivity)
  nlinarith

theorem boundaryInterval_layer_range (k : ℕ) (hk : 2 ≤ k)
    (hlarge : 4 * Real.exp (100 : ℝ) ≤ (2 : ℝ) ^ k)
    {l n : ℕ} {b : ℚ} (hn : n ∈ evolution.boundaryInterval l b)
    (hnlo : 2 ^ k ≤ n) (hnhi : n < 2 ^ (k + 1)) : k - 2 ≤ l ∧ l ≤ k + 1 := by
  have hlower : k - 2 ≤ l := boundaryInterval_large_layer hn
    (by simpa only [Nat.sub_add_cancel hk] using hnlo)
  have hnloR : (2 : ℝ) ^ k / 2 ≤ (n : ℝ) := by
    have hnat : (2 : ℝ) ^ k ≤ n := by exact_mod_cast hnlo
    have hp : (0 : ℝ) < 2 ^ k := by positivity
    linarith
  have hnhiR : (n : ℝ) ≤ 4 * (2 : ℝ) ^ k := by
    have hnat : (n : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hnhi
    rw [pow_succ] at hnat
    have hp : (0 : ℝ) < 2 ^ k := by positivity
    linarith
  have hlocal := boundary_center_local_width k hlarge hn hnloR hnhiR
  have hCtail : Real.exp (100 : ℝ) ≤ (PhaseEvolution.boundaryCenter l b : ℝ) := by linarith [hlocal.1]
  have hC2 : (2 : ℝ) ≤ (PhaseEvolution.boundaryCenter l b : ℝ) := by
    linarith [Real.add_one_le_exp (100 : ℝ)]
  have hCup := evolution.boundaryInterval_center_lower hn hC2
  have hphase : (1 : ℝ) ≤ b := by exact_mod_cast (evolution_phase_bounds l b hn.1.1).1
  have hClo : (2 : ℝ) ^ l ≤ (PhaseEvolution.boundaryCenter l b : ℝ) := by
    unfold PhaseEvolution.boundaryCenter
    push_cast
    nlinarith [show (0 : ℝ) < 2 ^ l by positivity]
  have hnhi' : (n : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hnhi
  have hChi : (PhaseEvolution.boundaryCenter l b : ℝ) < (2 : ℝ) ^ (k + 2) := by
    rw [show k + 2 = k + 1 + 1 by omega, pow_succ]
    linarith
  refine ⟨hlower, ?_⟩
  by_contra hl
  have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k + 2 ≤ l)
  linarith

theorem boundary_layer_residue_count (k X d a : ℕ) (hk : 2 ≤ k) (hd : 0 < d)
    (hlarge : 4 * Real.exp (100 : ℝ) ≤ (2 : ℝ) ^ k)
    (hsmall : 10000 * (2 * k + 1 : ℝ) * boundaryWidth ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k)
    (hXhi : X ≤ 2 ^ (k + 1)) :
    (layerResidueCount evolution.boundaryPoints k X d a : ℝ) ≤
      320 * (2 : ℝ) ^ k / ((d : ℝ) * k) + 60 * k := by
  let P : ℝ := 2 ^ k
  let W := boundaryWidth P
  let J := Finset.Icc (k - 2) (k + 1)
  let A := evolution.phases (k + 1)
  let B := fun l : ℕ => fun b : ℚ => (Finset.Ico (2 ^ k) X).filter
    (fun n : ℕ => |(n : ℝ) - (PhaseEvolution.boundaryCenter l b : ℝ)| ≤ 8 * W ∧ n % d = a % d)
  let T := (Finset.Ico (2 ^ k) X).filter (fun n => n ∈ evolution.boundaryPoints ∧ n % d = a % d)
  have hP : 0 < P := by dsimp [P]; positivity
  have hW : 0 < W := boundaryWidth_pos (one_le_pow₀ (by norm_num))
  have hWtiny : 10000 * W ≤ P := by
    have hkw := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hW.le
    nlinarith
  have hsubset : T ⊆ J.biUnion (fun l => A.biUnion (B l)) := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hnb := Finset.mem_Ico.mp hn'.1
    obtain ⟨l, b, hselected, hwidth⟩ := hn'.2.1
    have hinterval : n ∈ evolution.boundaryInterval l b :=
      ⟨hselected, by simpa [PhaseEvolution.boundaryCenter] using hwidth⟩
    have hrange := boundaryInterval_layer_range k hk hlarge hinterval hnb.1 (hnb.2.trans_le hXhi)
    have hb : b ∈ A := evolution_phases_monotone hrange.2 hselected.1
    have hnlo : P / 2 ≤ (n : ℝ) := by
      have hq : P ≤ (n : ℝ) := by dsimp [P]; exact_mod_cast hnb.1
      linarith
    have hnhi : (n : ℝ) ≤ 4 * P := by
      have hq : (n : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast (hnb.2.trans_le hXhi)
      rw [pow_succ] at hq
      linarith
    have hlocal := boundary_center_local_width k hlarge hinterval hnlo hnhi
    refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_Icc.mpr hrange, Finset.mem_biUnion.mpr ⟨b, hb, ?_⟩⟩
    exact Finset.mem_filter.mpr ⟨hn'.1, hinterval.2.trans hlocal.2.2, hn'.2.2⟩
  have hBbound : ∀ l ∈ J, ∀ b ∈ A, ((B l b).card : ℝ) ≤ 16 * W / d + 3 := by
    intro l hl b hb
    let C : ℝ := PhaseEvolution.boundaryCenter l b
    have hlower := (Finset.mem_Icc.mp hl).1
    have hphase : (1 : ℝ) ≤ b := by exact_mod_cast (evolution_phase_bounds (k + 1) b hb).1
    have hClo0 : (2 : ℝ) ^ l ≤ C := by
      dsimp [C, PhaseEvolution.boundaryCenter]
      push_cast
      nlinarith [show (0 : ℝ) < 2 ^ l by positivity]
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlower
    have hpower : P = (2 : ℝ) ^ (k - 2) * 4 := by
      have hnat : (2 : ℕ) ^ k = 2 ^ (k - 2) * 4 := by
        calc
          (2 : ℕ) ^ k = 2 ^ ((k - 2) + 2) := by rw [Nat.sub_add_cancel hk]
          _ = 2 ^ (k - 2) * 2 ^ 2 := pow_add _ _ _
          _ = _ := rfl
      dsimp [P]
      exact_mod_cast hnat
    have hClo : P / 4 ≤ C := by nlinarith
    have hu : 0 ≤ C - 8 * W := by nlinarith
    have huv : C - 8 * W ≤ C + 8 * W := by linarith
    have hcount := card_residue_in_real_interval (B l b) d a hd hu huv (by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hdist := abs_le.mp hn'.2.1
      exact ⟨by linarith, by linarith, hn'.2.2⟩)
    have hlen : (C + 8 * W) - (C - 8 * W) = 16 * W := by ring
    rwa [hlen] at hcount
  have hUnionNat : T.card ≤ ∑ l ∈ J, ∑ b ∈ A, (B l b).card := by
    calc
      T.card ≤ (J.biUnion (fun l => A.biUnion (B l))).card := Finset.card_le_card hsubset
      _ ≤ ∑ l ∈ J, (A.biUnion (B l)).card := Finset.card_biUnion_le
      _ ≤ ∑ l ∈ J, ∑ b ∈ A, (B l b).card := Finset.sum_le_sum (fun l hl => Finset.card_biUnion_le)
  have hUnion : (T.card : ℝ) ≤ ∑ l ∈ J, ∑ b ∈ A, ((B l b).card : ℝ) := by exact_mod_cast hUnionNat
  have hJcard : J.card = 4 := by simp only [J, Nat.card_Icc]; omega
  have hAcard : (A.card : ℝ) ≤ 2 * k + 3 := by
    have h := grid_count_le_layer (k + 1)
    exact_mod_cast (by omega : A.card ≤ 2 * k + 3)
  have hbudget0 : (0 : ℝ) ≤ 16 * W / d + 3 := by positivity
  have hcounts : (T.card : ℝ) ≤ 4 * (2 * k + 3) * (16 * W / d + 3) := by
    calc
      (T.card : ℝ) ≤ ∑ l ∈ J, ∑ b ∈ A, ((B l b).card : ℝ) := hUnion
      _ ≤ ∑ l ∈ J, ∑ _b ∈ A, (16 * W / d + 3) :=
        Finset.sum_le_sum (fun l hl => Finset.sum_le_sum (fun b hb => hBbound l hl b hb))
      _ = 4 * (A.card : ℝ) * (16 * W / d + 3) := by simp [hJcard, mul_assoc]; ring
      _ ≤ 4 * (2 * k + 3) * (16 * W / d + 3) := by nlinarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hfactor : 4 * (2 * k + 3 : ℝ) ≤ 20 * k := by linarith
  have hcounts' := hcounts.trans (mul_le_mul_of_nonneg_right hfactor hbudget0)
  have hkw := boundaryWidth_dyadic_mul_layer_le_div k (by omega)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdiv := div_le_div_of_nonneg_right hkw hdR.le
  have hterm : 320 * (k : ℝ) * W / d ≤ 320 * P / ((d : ℝ) * k) := by
    calc
      _ = 320 * (((k : ℝ) * W) / d) := by ring
      _ ≤ 320 * (((P / k)) / d) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ = _ := by ring
  change (T.card : ℝ) ≤ _
  dsimp [P] at hterm
  calc
    _ ≤ 20 * (k : ℝ) * (16 * W / d + 3) := hcounts'
    _ = 320 * (k : ℝ) * W / d + 60 * k := by ring
    _ ≤ _ := by linarith

theorem eventually_boundary_layer_residue_count :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ k ≥ K, ∀ X d a : ℕ, 0 < d → X ≤ 2 ^ (k + 1) →
      (layerResidueCount evolution.boundaryPoints k X d a : ℝ) ≤
        320 * (2 : ℝ) ^ k / ((d : ℝ) * k) + 60 * k := by
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp eventually_width_small_for_split
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop : Filter.Tendsto (fun k : ℕ => (k : ℝ))
      Filter.atTop Filter.atTop).eventually_ge_atTop (4 * Real.exp (100 : ℝ)))
  refine ⟨max 2 (max K₁ K₂), le_max_left _ _, ?_⟩
  intro k hk X d a hd hX
  have hk2 : 2 ≤ k := (le_max_left _ _).trans hk
  have hk₁ : K₁ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk₂ : K₂ ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hlarge : 4 * Real.exp (100 : ℝ) ≤ (2 : ℝ) ^ k := by
    have hpow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    exact (hK₂ k hk₂).trans hpow
  exact boundary_layer_residue_count k X d a hk2 hd hlarge (hK₁ k hk₁) hX

noncomputable def transferConstant : ℝ :=
  320 + (6 * (540 + stageExponent 60) + 2) + 1240 * 244 * (Nat.clog 2 246 + 1)

theorem transferConstant_pos : 0 < transferConstant := by unfold transferConstant; positivity

theorem eventually_transferred_layer_residue_count :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ k ≥ K, ∀ X d a : ℕ, Odd d →
      2 ^ k ≤ X → X ≤ 2 ^ (k + 1) →
      (layerResidueCount evolution.transferred k X d a : ℝ) ≤
        transferConstant * (2 : ℝ) ^ k / ((d : ℝ) * k) + 64 * k := by
  obtain ⟨K, hKtwo, hK⟩ := eventually_boundary_layer_residue_count
  refine ⟨K, hKtwo, ?_⟩
  intro k hk X d a hd hXlo hXhi
  have hk0 : 0 < k := by omega
  have hG := hK k hk X d a hd.pos hXhi
  have hT := transition_layer_residue_count k X d a hk0 hd.pos hXhi
  have hH := height_layer_residue_count k X d a hk0 hd hXlo hXhi
  have hunion := layerResidueCount_union_le
    (evolution.boundaryPoints ∪ evolution.transitionPoints) evolution.heightPoints k X d a
  have hunion' := layerResidueCount_union_le evolution.boundaryPoints evolution.transitionPoints k X d a
  have hbound : (layerResidueCount evolution.transferred k X d a : ℝ) ≤
      layerResidueCount evolution.boundaryPoints k X d a +
        layerResidueCount evolution.transitionPoints k X d a +
          layerResidueCount evolution.heightPoints k X d a := by
    exact_mod_cast (hunion.trans (Nat.add_le_add_right hunion' _))
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  unfold transferConstant
  have heq : (320 + (6 * (540 + stageExponent 60) + 2) + 1240 * 244 * (Nat.clog 2 246 + 1) : ℝ) *
      (2 : ℝ) ^ k / ((d : ℝ) * k) =
      320 * (2 : ℝ) ^ k / ((d : ℝ) * k) +
      (6 * (540 + stageExponent 60) + 2 : ℝ) * (2 : ℝ) ^ k / ((d : ℝ) * k) +
      (1240 * 244 * (Nat.clog 2 246 + 1) : ℝ) * (2 : ℝ) ^ k / ((d : ℝ) * k) := by ring
  rw [heq]
  linarith

end TransferCounts
end Erdos197Density

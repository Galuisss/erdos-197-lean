import Erdos197Density.NoSplitCounts
import Erdos197Density.Counting
import Erdos197Density.TranslationBounds
import Erdos197Density.DyadicSummation

namespace Erdos197Density
open Filter

theorem SparseCountEstimate.tendsto_densityRatio_zero {S : Set ℕ} (hS : SparseCountEstimate S) :
    Tendsto (densityRatio S) atTop (nhds 0) := by
  obtain ⟨C, _, hC⟩ := hS
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall (densityRatio_nonneg S))
    (eventually_atTop.mpr ⟨2, fun X hX => ?_⟩) (hlog.const_div_atTop C)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  calc
    densityRatio S X ≤ (C * ((X : ℝ) / Real.log X)) / X :=
      div_le_div_of_nonneg_right (hC X hX) hXpos.le
    _ = C / Real.log X := by field_simp

namespace PhaseGrid

open Classical PhaseEvolution

noncomputable def noSplitNominalRed : Set ℕ :=
  {n | 1 ≤ n ∧ noSplitEvolution.nominalColor n = .red}

noncomputable def noSplitRetainedRed : Set ℕ :=
  {n | 1 ≤ n ∧ noSplitEvolution.nominalColor n = .red ∧ n ∉ noSplitEvolution.transferred}

theorem noSplit_nominal_red_block {i n : ℕ} (hlo : 4 ^ i ≤ n) (hhi : n < 2 * 4 ^ i) :
    n ∈ noSplitNominalRed := by
  have hfour : (4 : ℕ) ^ i = 2 ^ (2 * i) := by rw [pow_mul]; norm_num
  have hlog : layer n = 2 * i := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · simpa only [← hfour] using hlo
    · rw [pow_succ, ← hfour]
      omega
  refine ⟨(Nat.one_le_pow i 4 (by decide)).trans hlo, ?_⟩
  simp [noSplit_nominalColor, hlog]

/-- Red dyadic blocks have asymptotic peak proportion two thirds. -/
theorem noSplit_nominal_peak (j : ℕ) :
    (2 / 3 : ℝ) * (2 * (4 : ℝ) ^ j) - 1 / 3 ≤
      count noSplitNominalRed (2 * 4 ^ j) := by
  let blocks := fun i : ℕ => Finset.Ico (4 ^ i) (2 * 4 ^ i)
  let U := (Finset.range (j + 1)).biUnion blocks
  have hbetween : ∀ i l : ℕ, i < l → 2 * 4 ^ i ≤ 4 ^ l := by
    intro i l hil
    have hp := Nat.pow_le_pow_right (by decide : 0 < 4) (show i + 1 ≤ l by omega)
    rw [pow_succ] at hp
    omega
  have hdis : (↑(Finset.range (j + 1)) : Set ℕ).PairwiseDisjoint blocks := by
    intro i _ l _ hil
    apply Finset.disjoint_left.mpr
    intro n hni hnl
    obtain ⟨hin, hni⟩ := Finset.mem_Ico.mp hni
    obtain ⟨hln, hnl⟩ := Finset.mem_Ico.mp hnl
    rcases lt_or_gt_of_ne hil with h | h
    · have := hbetween i l h
      omega
    · have := hbetween l i h
      omega
  have hsubset : U ⊆ (Finset.Icc 1 (2 * 4 ^ j)).filter (· ∈ noSplitNominalRed) := by
    intro n hn
    obtain ⟨i, hi, hni⟩ := Finset.mem_biUnion.mp hn
    have hi' : i ≤ j := by have := Finset.mem_range.mp hi; omega
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hni
    have hp := Nat.pow_le_pow_right (by decide : 0 < 4) hi'
    have hred := noSplit_nominal_red_block hlo hhi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hred.1, by omega⟩, hred⟩
  have hcard : U.card = ∑ i ∈ Finset.range (j + 1), 4 ^ i := by
    rw [Finset.card_biUnion hdis]
    apply Finset.sum_congr rfl
    intro i _
    simp only [blocks, Nat.card_Ico]
    omega
  have hsum := geom_sum_mul_add (3 : ℕ) (j + 1)
  have hbound : U.card ≤ count noSplitNominalRed (2 * 4 ^ j) := by
    simpa only [count, intervalCount, max_self] using Finset.card_le_card hsubset
  norm_num only [show (3 : ℕ) + 1 = 4 by decide] at hsum
  rw [← hcard] at hsum
  have hsumR : (U.card : ℝ) * 3 + 1 = (4 : ℝ) ^ (j + 1) := by exact_mod_cast hsum
  have hboundR : (U.card : ℝ) ≤ count noSplitNominalRed (2 * 4 ^ j) := by exact_mod_cast hbound
  rw [pow_succ] at hsumR
  linarith

theorem noSplit_red_count_loss (X : ℕ) :
    count noSplitNominalRed X ≤ count noSplitRetainedRed X + count noSplitEvolution.transferred X := by
  have hsubset : (Finset.Icc 1 X).filter (· ∈ noSplitNominalRed) ⊆
      ((Finset.Icc 1 X).filter (· ∈ noSplitRetainedRed)) ∪
        ((Finset.Icc 1 X).filter (· ∈ noSplitEvolution.transferred)) := by
    intro n hn
    obtain ⟨hnb, hnred⟩ := Finset.mem_filter.mp hn
    by_cases ht : n ∈ noSplitEvolution.transferred
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnb, ht⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnb, hnred.1, hnred.2, ht⟩)
  exact (Finset.card_le_card hsubset).trans (Finset.card_union_le _ _)


theorem noSplit_red_count_lower (tailIndex X : ℕ) :
    count noSplitNominalRed X ≤ count (noSplitEvolution.red tailIndex) X +
      count noSplitEvolution.transferred X + stageBoundary tailIndex := by
  let shift := stageBoundary tailIndex - 1
  have hsets : translateToPositive noSplitRetainedRed shift = noSplitEvolution.red tailIndex := by
    ext n
    have hpoint : n + shift = liftedPoint tailIndex n := by
      have hM : 1 ≤ stageBoundary tailIndex := Nat.one_le_two_pow
      dsimp [shift, liftedPoint]
      omega
    simp only [translateToPositive, noSplitRetainedRed, red, Set.mem_ofPred_eq, ← hpoint]
    constructor
    · rintro ⟨hn, _, hc, ht⟩
      exact ⟨hn, hc, ht⟩
    · rintro ⟨hn, hc, ht⟩
      exact ⟨hn, by omega, hc, ht⟩
  have htrans := count_translate_add noSplitRetainedRed shift X
  rw [hsets] at htrans
  have hmono := count_mono noSplitRetainedRed (show X ≤ X + shift by omega)
  have hcut := count_le noSplitRetainedRed shift
  have hloss := noSplit_red_count_loss X
  dsimp [shift] at *
  omega


/-- Fixed truncation and translation preserve the red peak lower bound. -/
theorem noSplit_red_upperDensity (hSparse : SparseCountEstimate noSplitEvolution.transferred)
    (tailIndex : ℕ) : (2 / 3 : ℝ) ≤ upperDensity (noSplitEvolution.red tailIndex) := by
  let X : ℕ → ℕ := fun j => 2 * 4 ^ j
  have hX : Tendsto X atTop atTop :=
    Tendsto.const_mul_atTop' (by decide : 0 < (2 : ℕ))
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ)))
  have hXR : Tendsto (fun j => (X j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hX
  let L : ℕ → ℝ := fun j => (2 / 3 : ℝ) -
    (1 / 3 + stageBoundary tailIndex) / X j - densityRatio noSplitEvolution.transferred (X j)
  have hL : Tendsto L atTop (nhds (2 / 3 : ℝ)) := by
    simpa only [L, Function.comp_apply, sub_zero] using
      (tendsto_const_nhds.sub (hXR.const_div_atTop (1 / 3 + stageBoundary tailIndex))).sub
        (hSparse.tendsto_densityRatio_zero.comp hX)
  have hbound : ∀ j, L j ≤ densityRatio (noSplitEvolution.red tailIndex) (X j) := by
    intro j
    have hpeak := noSplit_nominal_peak j
    have hloss : (count noSplitNominalRed (X j) : ℝ) ≤
        (count (noSplitEvolution.red tailIndex) (X j) : ℝ) +
          count noSplitEvolution.transferred (X j) + stageBoundary tailIndex := by
      exact_mod_cast noSplit_red_count_lower tailIndex (X j)
    have hcast : (X j : ℝ) = 2 * (4 : ℝ) ^ j := by simp [X]
    rw [← hcast] at hpeak
    have hraw := hpeak.trans hloss
    have hpos : (0 : ℝ) < X j := by dsimp [X]; positivity
    change (2 / 3 : ℝ) - (1 / 3 + stageBoundary tailIndex) / X j -
      (count noSplitEvolution.transferred (X j) : ℝ) / X j ≤
        (count (noSplitEvolution.red tailIndex) (X j) : ℝ) / X j
    apply (le_div_iff₀ hpos).mpr
    field_simp
    nlinarith
  apply le_limsup_of_le (densityRatio_bddAbove _)
  intro b hb
  exact le_of_tendsto hL ((hX.eventually hb).mono fun j hj => (hbound j).trans hj)


theorem alpha_lower_of_noSplit_sparse (hSparse : SparseCountEstimate noSplitEvolution.transferred) :
    (2 / 3 : ℝ) ≤ alpha := by
  obtain ⟨tail₀, htail⟩ := noSplit_eventually_principal_permutable
  exact (noSplit_red_upperDensity hSparse tail₀).trans (htail tail₀ le_rfl).1.upperDensity_le_alpha


/-- All transfers in the one-leaf construction have logarithmically small density. -/
theorem noSplit_transferred_sparse : SparseCountEstimate noSplitEvolution.transferred := by
  apply DyadicSummation.sparseCountEstimate_of_layer_bound
  obtain ⟨C, hC, hbound⟩ := noSplit_transferred_layer_bound
  exact ⟨C, hC, 2, hbound⟩

end PhaseGrid

/-- The one-leaf red construction realizes upper density at least two thirds. -/
theorem alpha_lower_bound : (2 / 3 : ℝ) ≤ alpha :=
  PhaseGrid.alpha_lower_of_noSplit_sparse PhaseGrid.noSplit_transferred_sparse

end Erdos197Density

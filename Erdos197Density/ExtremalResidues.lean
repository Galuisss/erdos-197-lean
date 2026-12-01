import Erdos197Density.ResidueTraceBounds

namespace Erdos197Density

open Filter
open scoped Topology
noncomputable section
open Classical

theorem sum_residueDensityRatio (S : Set ℕ) (X q : ℕ) (hq : 0 < q) :
    (∑ r : Fin q, residueDensityRatio S X q r) = (q : ℝ) * densityRatio S X := by
  have hh : (∑ r : Fin q, (residueCount S X q r : ℝ)) = (count S X : ℝ) := by
    exact_mod_cast sum_residueCount S X q hq
  unfold residueDensityRatio densityRatio
  rw [← Finset.sum_div, ← Finset.mul_sum, hh]
  ring

theorem sum_windowResidueDensityRatio (S : Set ℕ) (ratio : ℝ) (N q : ℕ) (hq : 0 < q) :
    (∑ r : Fin q, windowResidueDensityRatio S ratio N q r) =
      (q : ℝ) * windowDensityRatio S ratio N := by
  have hh : (∑ r : Fin q, (intervalResidueCount S N ⌊ratio * N⌋₊ q r : ℝ)) =
      (intervalCount S N ⌊ratio * N⌋₊ : ℝ) := by
    exact_mod_cast sum_intervalResidueCount S N ⌊ratio * N⌋₊ q hq
  unfold windowResidueDensityRatio windowDensityRatio
  rw [← Finset.sum_div, ← Finset.mul_sum, hh]
  ring

/-- A nearly extremal average forces every bounded coordinate to be nearly extremal. -/
theorem abs_residue_sub_le_of_sum {q : ℕ} (hq : 0 < q) (f : Fin q → ℝ) {v e : ℝ}
    (he : 0 ≤ e) (hupper : ∀ r, f r ≤ v + e)
    (hsum : (q : ℝ) * (v - e) ≤ ∑ r, f r) :
    ∀ r, |f r - v| ≤ 2 * (q : ℝ) * e := by
  intro r
  have hrest := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q)).erase r)
    (fun i _ => hupper i)
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hrest
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at hrest
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Fin q)) f (Finset.mem_univ r)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  apply abs_le.mpr
  constructor <;> nlinarith [hupper r]

/-- Extremal multiplicative windows can satisfy fixed finite residue constraints simultaneously. -/
theorem exists_extremal_residue_windows (C q : ℕ) (hC : 2 ≤ C) (hq : 0 < q)
    (P : ℕ → Set ℕ → ℕ → Prop)
    (hP : ∀ i S, Permutable S → ∀ᶠ N in atTop, P i S N) :
    ∃ (S : ℕ → Set ℕ) (N : ℕ → ℕ),
      (∀ i, Permutable (S i)) ∧ (∀ i, i ≤ N i) ∧ (∀ i, P i (S i) (N i)) ∧
      Tendsto N atTop atTop ∧
      Tendsto (fun i => windowDensityRatio (S i) C (N i)) atTop (nhds (sigma C)) ∧
      ∀ r : Fin q, Tendsto (fun i => windowResidueDensityRatio (S i) C (N i) q r)
        atTop (nhds (sigma C)) := by
  let e := fun i : ℕ => (1 : ℝ) / (i + 1)
  have he : ∀ i, 0 < e i := by intro i; dsimp [e]; positivity
  have hselect : ∀ i, ∃ S : Set ℕ, Permutable S ∧ ∃ N : ℕ, i ≤ N ∧ P i S N ∧
      (∀ r : Fin q, windowResidueDensityRatio S C N q r < sigma C + e i) ∧
      sigma C - e i < windowDensityRatio S C N ∧ windowDensityRatio S C N < sigma C + e i := by
    intro i
    have hcond : ∀ S, Permutable S → ∀ᶠ N in atTop,
        P i S N ∧ ∀ r : Fin q, windowResidueDensityRatio S C N q r < sigma C + e i := by
      intro S hS
      apply (hP i S hS).and
      exact eventually_all.mpr (fun r => hS.eventually_windowResidueDensityRatio_lt_sigma hC hq r.isLt (he i))
    obtain ⟨S, hS, N, hN, ⟨hp, hr⟩, hlo, hhi⟩ :=
      exists_extremal_window C (he i) i _ hcond
    exact ⟨S, hS, N, hN, hp, hr, hlo, hhi⟩
  choose S hS N hN hPi hupper hlow hglobalupper using hselect
  have heps : Tendsto e atTop (nhds 0) := by
    have ht : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun i => by linarith) tendsto_natCast_atTop_atTop
    exact ht.const_div_atTop 1
  refine ⟨S, N, hS, hN, hPi, tendsto_atTop_mono hN tendsto_id, ?_, ?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero (fun _ => abs_nonneg _) _ heps
    intro i
    exact abs_le.mpr ⟨by linarith [hlow i], by linarith [hglobalupper i]⟩
  · intro r
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    have herr : Tendsto (fun i => 2 * (q : ℝ) * e i) atTop (nhds 0) := by
      simpa using heps.const_mul (2 * (q : ℝ))
    apply squeeze_zero (fun _ => abs_nonneg _) _ herr
    intro i
    apply abs_residue_sub_le_of_sum hq _ (he i).le (fun r => (hupper i r).le) _ r
    rw [sum_windowResidueDensityRatio _ _ _ _ hq]
    exact mul_le_mul_of_nonneg_left (hlow i).le (Nat.cast_nonneg q)

/-- The initial-segment extremal sequence has the same finite-residue homogeneity. -/
theorem exists_extremal_residue_initials (q : ℕ) (hq : 0 < q)
    (P : ℕ → Set ℕ → ℕ → Prop)
    (hP : ∀ i S, Permutable S → ∀ᶠ X in atTop, P i S X) :
    ∃ (S : ℕ → Set ℕ) (X : ℕ → ℕ),
      (∀ i, Permutable (S i)) ∧ (∀ i, i ≤ X i) ∧ (∀ i, P i (S i) (X i)) ∧
      Tendsto X atTop atTop ∧
      Tendsto (fun i => densityRatio (S i) (X i)) atTop (nhds alpha) ∧
      ∀ r : Fin q, Tendsto (fun i => residueDensityRatio (S i) (X i) q r)
        atTop (nhds alpha) := by
  let e := fun i : ℕ => (1 : ℝ) / (i + 1)
  have he : ∀ i, 0 < e i := by intro i; dsimp [e]; positivity
  have hselect : ∀ i, ∃ S : Set ℕ, Permutable S ∧ ∃ X : ℕ, i ≤ X ∧ P i S X ∧
      (∀ r : Fin q, residueDensityRatio S X q r < alpha + e i) ∧
      alpha - e i < densityRatio S X ∧ densityRatio S X < alpha + e i := by
    intro i
    have hcond : ∀ S, Permutable S → ∀ᶠ X in atTop,
        P i S X ∧ ∀ r : Fin q, residueDensityRatio S X q r < alpha + e i := by
      intro S hS
      apply (hP i S hS).and
      exact eventually_all.mpr (fun r => hS.eventually_residueDensityRatio_lt_alpha hq r.isLt (he i))
    obtain ⟨S, hS, X, hX, ⟨hp, hr⟩, hlo, hhi⟩ := exists_extremal_initial (he i) i _ hcond
    exact ⟨S, hS, X, hX, hp, hr, hlo, hhi⟩
  choose S hS X hX hPi hupper hlow hglobalupper using hselect
  have heps : Tendsto e atTop (nhds 0) := by
    have ht : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun i => by linarith) tendsto_natCast_atTop_atTop
    exact ht.const_div_atTop 1
  refine ⟨S, X, hS, hX, hPi, tendsto_atTop_mono hX tendsto_id, ?_, ?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero (fun _ => abs_nonneg _) _ heps
    intro i
    exact abs_le.mpr ⟨by linarith [hlow i], by linarith [hglobalupper i]⟩
  · intro r
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    have herr : Tendsto (fun i => 2 * (q : ℝ) * e i) atTop (nhds 0) := by
      simpa using heps.const_mul (2 * (q : ℝ))
    apply squeeze_zero (fun _ => abs_nonneg _) _ herr
    intro i
    apply abs_residue_sub_le_of_sum hq _ (he i).le (fun r => (hupper i r).le) _ r
    rw [sum_residueDensityRatio _ _ _ hq]
    exact mul_le_mul_of_nonneg_left (hlow i).le (Nat.cast_nonneg q)

end
end Erdos197Density

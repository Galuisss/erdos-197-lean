import Erdos197Density.AlphaImages
import Erdos197Density.AlphaCutAlgebra
import Erdos197Density.AlphaStopping
import Erdos197Density.RankRowFractions

namespace Erdos197Density

noncomputable section
open Classical

private theorem scale_card_inequality {a b q X : ℕ} (h : a ≤ b) :
    (q : ℝ) * a / X ≤ (q : ℝ) * b / X := by
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Nat.cast_nonneg q)) (Nat.cast_nonneg X)

/-- A bound on all fine classes descends to every coarse class. -/
theorem residue_mass_coarsen_upper (S : Set ℕ) {a b q m : ℕ} {v : ℝ}
    (ha : 1 ≤ a) (hq : 0 < q) (hm : 0 < m) (X : ℕ)
    (h : ∀ r : Fin (q * m), ((q * m : ℕ) : ℝ) *
      (intervalResidueCount S a b (q * m) r : ℝ) / X ≤ v) :
    ∀ r : Fin q, (q : ℝ) * (intervalResidueCount S a b q r : ℝ) / X ≤ v := by
  intro r
  have hc : (intervalResidueCount S a b q r : ℝ) =
      ∑ j : Fin m, (intervalResidueCount S a b (q * m) (r.val + q * j.val) : ℝ) := by
    exact_mod_cast intervalResidueCount_refinement S ha hq hm r.isLt
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin m) _ => h
    ⟨r.val + q * j.val, by nlinarith [r.isLt, j.isLt]⟩)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  change (∑ j : Fin m, ((q * m : ℕ) : ℝ) *
    (intervalResidueCount S a b (q * m) (r.val + q * j.val) : ℝ) / X) ≤ (m : ℝ) * v at hs
  rw [← Finset.sum_div, ← Finset.mul_sum, ← hc] at hs
  push_cast at hs
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have heq : (q : ℝ) * m * (intervalResidueCount S a b q r : ℝ) / X =
      (m : ℝ) * ((q : ℝ) * (intervalResidueCount S a b q r : ℝ) / X) := by ring
  rw [heq] at hs
  exact (mul_le_mul_iff_right₀ hmR).mp hs

private theorem prefix_hole_whole_card (S : Set ℕ) (rank : ℕ → ℕ) (cut X q : ℕ)
    (r : Fin q) :
    ((((Finset.Icc 1 X).filter (fun n => n % q = r.val)).filter
      (fun n => n ∈ rankPrefix S rank cut ∨ n ∉ S))).card =
      intervalResidueCount (rankPrefix S rank cut) 1 X q r + intervalResidueCount Sᶜ 1 X q r := by
  rw [intervalResidueCount_eq_filter _ le_rfl r.isLt,
    intervalResidueCount_eq_filter _ le_rfl r.isLt, Finset.filter_or]
  have heq : (((Finset.Icc 1 X).filter (fun n => n % q = r.val)).filter (· ∈ Sᶜ)) =
      (((Finset.Icc 1 X).filter (fun n => n % q = r.val)).filter (· ∉ S)) := by
    ext n; simp only [Finset.mem_filter, Set.mem_compl_iff]
  rw [heq, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro n hn hm
  exact (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hn).2.1

/-- The winning half or full class forces marked-or-missing mass in every coarse class. -/
theorem Admissible.alpha_cut_marked_or_missing_lower {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) {cut X B q : ℕ} {error hole : ℝ}
    (hq : 0 < q) (hB : 1 ≤ B) (he : 0 ≤ error) (hhole : hole ≤ 2 / 41)
    (anchor : Fin (12 * q) → ℕ) (hmem : ∀ s, anchor s ∈ S)
    (hmod : ∀ s, anchor s % (12 * q) = s.val) (hsmall : ∀ s, anchor s < B)
    (hbefore : ∀ s y, B ≤ y → y ∈ S → rank (anchor s) < rank y)
    (hwidth : (100 : ℝ) * q * (B + 1) / X ≤ error)
    (hhalfupper : ∀ r : Fin (3 * q), ((3 * q : ℕ) : ℝ) *
      (intervalResidueCount (rankPrefix S rank cut) 1 (X / 2) (3 * q) r : ℝ) / X ≤ 8 / 41 + error)
    (hquarter : ∀ r : Fin (3 * q), ((3 * q : ℕ) : ℝ) *
      (intervalResidueCount Positives ((3 * X) / 4 + 1) X (3 * q) r : ℝ) / X ≤ 1 / 4 + error)
    (hwin : (∃ r : Fin (3 * q), 8 / 41 - error ≤ ((3 * q : ℕ) : ℝ) *
      (intervalResidueCount (rankPrefix S rank cut) 1 (X / 2) (3 * q) r : ℝ) / X) ∨
      (∃ r : Fin (3 * q), 25 / 41 - error ≤ ((3 * q : ℕ) : ℝ) *
      (intervalResidueCount (rankPrefix S rank cut) 1 X (3 * q) r : ℝ) / X))
    (hc : ∀ r : Fin q, (q : ℝ) * (intervalResidueCount Sᶜ 1 (X / 3) q r : ℝ) / X ≤
      hole - 1 / 99 + error)
    (h₁ : ∀ r : Fin q, (q : ℝ) * (intervalResidueCount Sᶜ (X / 6) (X / 4) q r : ℝ) / X ≤
      5 * hole / 6 - 3 / 172 + error)
    (h₂ : ∀ r : Fin (2 * q), ((2 * q : ℕ) : ℝ) *
      (intervalResidueCount Sᶜ (X / 3) (X / 2) (2 * q) r : ℝ) / X ≤ 2 * hole / 3 + error) :
    ∀ s : Fin q, 16 / 41 - 32 * error ≤
      (q : ℝ) * (intervalResidueCount (rankPrefix S rank cut) 1 X q s : ℝ) / X +
      (q : ℝ) * (intervalResidueCount Sᶜ 1 X q s : ℝ) / X := by
  let P := fun n => n ∈ rankPrefix S rank cut ∨ n ∉ S
  have hwidth₁ : (54 : ℝ) * q * B / X ≤ error := by
    have hp : (0 : ℝ) ≤ (q : ℝ) / X := by positivity
    have hBR : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    have heq : (100 : ℝ) * q * (B + 1) / X =
      100 * ((q : ℝ) / X) * B + 100 * ((q : ℝ) / X) := by ring
    rw [heq] at hwidth
    have ht : (54 : ℝ) * q * B / X = 54 * ((q : ℝ) / X) * B := by ring
    rw [ht]
    nlinarith [mul_nonneg hp hBR]
  have hwidth₂ : (3 : ℝ) * q * (6 * B + 2) / X ≤ error := by
    have hp : (0 : ℝ) ≤ (q : ℝ) / X := by positivity
    have hBR : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    have heq : (100 : ℝ) * q * (B + 1) / X =
      100 * ((q : ℝ) / X) * B + 100 * ((q : ℝ) / X) := by ring
    rw [heq] at hwidth
    have ht : (3 : ℝ) * q * (6 * B + 2) / X =
      18 * ((q : ℝ) / X) * B + 6 * ((q : ℝ) / X) := by ring
    rw [ht]
    nlinarith [mul_nonneg hp hBR]
  have hwhole (s : Fin q) :
      (q : ℝ) * ((((Finset.Icc 1 X).filter (fun n => n % q = s.val)).filter P).card : ℝ) / X =
      (q : ℝ) * (intervalResidueCount (rankPrefix S rank cut) 1 X q s : ℝ) / X +
      (q : ℝ) * (intervalResidueCount Sᶜ 1 X q s : ℝ) / X := by
    dsimp only [P]
    rw [prefix_hole_whole_card, Nat.cast_add]
    ring
  rcases hwin with ⟨r, hr⟩ | ⟨r, hr⟩
  · let Y := (((Finset.Icc 1 (X / 2)).filter (fun n => n % (3 * q) = r.val)).filter
        (· ∈ rankPrefix S rank cut))
    have hY : Y ⊆ Finset.Icc 1 (X / 2) := by
      intro y hy; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
    have hp : ∀ y ∈ Y, y ∈ rankPrefix S rank cut := by
      intro y hy; exact (Finset.mem_filter.mp hy).2
    have hclass : ∀ y ∈ Y, y ≡ r.val [MOD 3 * q] := by
      intro y hy
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt r.isLt] using
        (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
    have hcard : Y.card = intervalResidueCount (rankPrefix S rank cut) 1 (X / 2) (3 * q) r :=
      (intervalResidueCount_eq_filter _ le_rfl r.isLt).symm
    have hloss := scale_card_inequality (q := 6 * q) (X := X)
      (alphaFullTrim_card_loss (X := X) (B := B)
        (hY.trans (Finset.Icc_subset_Icc le_rfl (Nat.div_le_self X 2))))
    push_cast at hloss hr
    rw [hcard] at hloss
    intro s
    have hi := h.alpha_half_image_mass_le hq hB anchor hmem hmod hsmall hbefore Y hY hp r hclass s
    rw [hwhole] at hi
    linear_combination hloss + hi + 2 * hr + hwidth₁ + 29 * he
  · let Y := (((Finset.Icc 1 X).filter (fun n => n % (3 * q) = r.val)).filter
        (· ∈ rankPrefix S rank cut))
    have hY : Y ⊆ Finset.Icc 1 X := by
      intro y hy; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
    have hp : ∀ y ∈ Y, y ∈ rankPrefix S rank cut := by
      intro y hy; exact (Finset.mem_filter.mp hy).2
    have hclass : ∀ y ∈ Y, y ≡ r.val [MOD 3 * q] := by
      intro y hy
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt r.isLt] using
        (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
    have hcard : Y.card = intervalResidueCount (rankPrefix S rank cut) 1 X (3 * q) r :=
      (intervalResidueCount_eq_filter _ le_rfl r.isLt).symm
    have hhalfcard : (Y.filter (fun y => y ≤ X / 2)).card =
        intervalResidueCount (rankPrefix S rank cut) 1 (X / 2) (3 * q) r := by
      rw [intervalResidueCount_eq_filter _ le_rfl r.isLt]
      congr 1
      ext y
      simp only [Y, Finset.mem_filter, Finset.mem_Icc]
      have hh := Nat.div_le_self X 2
      constructor
      · tauto
      · rintro ⟨⟨⟨hy1, hyhalf⟩, hmod⟩, hpref⟩
        exact ⟨⟨⟨⟨hy1, hyhalf.trans hh⟩, hmod⟩, hpref⟩, hyhalf⟩
    have hquartercard : ((Finset.Icc ((3 * X) / 4 + 1) X).filter
        (fun y => y % (3 * q) = r.val % (3 * q))).card =
        intervalResidueCount Positives ((3 * X) / 4 + 1) X (3 * q) r := by
      rw [intervalResidueCount_positives_eq_filter (by omega) r.isLt,
        Nat.mod_eq_of_lt r.isLt]
    have hfullLoss := scale_card_inequality (q := 2 * q) (X := X)
      (alphaFullTrim_card_loss (B := B) hY)
    have hmidLoss := scale_card_inequality (q := 3 * q) (X := X)
      (alphaMiddleTrim_card_loss (B := B) hY hclass)
    rw [hcard] at hfullLoss hmidLoss
    rw [hhalfcard, hquartercard] at hmidLoss
    have hhalf := hhalfupper r
    have hlast := hquarter r
    push_cast at hfullLoss hmidLoss hhalf hlast hr
    intro s
    have hl := h.alpha_lower_image_mass_le hq hB anchor hmem hmod hsmall hbefore Y hp r hclass hc s
    have hu := h.alpha_upper_image_mass_le hq hB anchor hmem hmod hsmall hbefore Y hp r hclass h₁ h₂ s
    have hadd := alpha_target_mass_add_le P X q s
    rw [hwhole] at hadd
    have hh := alpha_full_branch_lower (h := hole) (error := 2 * error)
      (full := ((3 * q : ℕ) : ℝ) * Y.card / X)
      (half := ((3 * q : ℕ) : ℝ) * (Y.filter (fun y => y ≤ X / 2)).card / X + error)
      (quarter := ((3 * q : ℕ) : ℝ) *
        (intervalResidueCount Positives ((3 * X) / 4 + 1) X (3 * q) r : ℝ) / X)
      (middle := ((3 * q : ℕ) : ℝ) * (alphaMiddleTrim Y X B).card / X)
      (hc := hole - 1 / 99 + error) (h₁ := 5 * hole / 6 - 3 / 172 + error)
      (h₂ := 2 * hole / 3 + error)
      (low := (q : ℝ) * (((alphaLowerTargets X q s).filter P).card : ℝ) / X)
      (high := (q : ℝ) * (((alphaUpperTargets X q s).filter P).card : ℝ) / X)
      (total := (q : ℝ) * (intervalResidueCount (rankPrefix S rank cut) 1 X q s : ℝ) / X +
        (q : ℝ) * (intervalResidueCount Sᶜ 1 X q s : ℝ) / X)
      hhole (by positivity)
      (by rw [hcard]; push_cast; linarith)
      (by rw [hhalfcard]; push_cast; linarith)
      (by push_cast; linarith)
      (by rw [hcard, hhalfcard]; push_cast; linear_combination hmidLoss + hwidth₂)
      (by linarith) (by linarith) (by linarith)
      (by rw [hcard]; push_cast; linear_combination hl + hfullLoss + (1 / 3 : ℝ) * hwidth₁ + (5 / 3 : ℝ) * he)
      (by push_cast; linear_combination hu + 2 * he) (by linarith)
    linarith


/-- The physical alpha-cut masses give the fair row fractions, including lattice rounding. -/
theorem Rows.alpha_expectedResidueFraction_bounds {S : Set ℕ} {rank : ℕ → ℕ}
    {cut X q : ℕ} {error : ℝ} (hX : 0 < X) (hq : 0 < q) (he : 0 ≤ error)
    (hround : (q : ℝ) / X ≤ error)
    (hupper : ∀ s : Fin q, (q : ℝ) *
      (intervalResidueCount (rankPrefix S rank cut) 1 X q s : ℝ) / X ≤ 25 / 41 + error)
    (hlower : ∀ s : Fin q, 16 / 41 - 32 * error ≤
      (q : ℝ) * (intervalResidueCount (rankPrefix S rank cut) 1 X q s : ℝ) / X +
      (q : ℝ) * (intervalResidueCount Sᶜ 1 X q s : ℝ) / X)
    (hholes : ∀ s : Fin q, (q : ℝ) * (intervalResidueCount Sᶜ 1 X q s : ℝ) / X ≤ 2 / 41 + error) :
    ∀ r < q, 15 / 41 - 65 * error ≤
      expectedResidueFraction (ofRank S rank cut 1 1 X) q r ∧
      expectedResidueFraction (ofRank S rank cut 1 1 X) q r ≤ 26 / 41 + 65 * error := by
  intro r hr
  let s : Fin q := ⟨(1 + r) % q, Nat.mod_lt _ hq⟩
  have hfair := alpha_fair_fraction_bounds (error := 32 * error) (visited :=
      (q : ℝ) * (intervalResidueCount (rankPrefix S rank cut) 1 X q s : ℝ) / X)
    (holes := (q : ℝ) * (intervalResidueCount Sᶜ 1 X q s : ℝ) / X)
    (by positivity) (by linarith [hupper s]) (hlower s) (by linarith [hholes s])
  have heq := expectedOneMass_ofRank_initial S rank cut X q r hr
  have hmod : (1 + r) % q = s.val % q := by dsimp only [s]; rw [Nat.mod_mod]
  rw [intervalResidueCount_congr_mod _ 1 X q hmod,
    intervalResidueCount_congr_mod Sᶜ 1 X q hmod] at heq
  have habs := abs_le.mp (expectedResidueFraction_ideal_error
    (ofRank S rank cut 1 1 X) hX hq hr)
  rw [heq] at habs
  constructor <;> linarith [hfair.1, hfair.2, habs.1, habs.2]

end
end Erdos197Density

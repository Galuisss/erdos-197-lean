import Erdos197Density.Statements

namespace Erdos197Density

open Filter
open scoped Topology

variable {S T : Set ℕ}

@[simp] theorem intervalCount_empty (a b : ℕ) : intervalCount ∅ a b = 0 := by
  simp [intervalCount]

@[simp] theorem count_empty (X : ℕ) : count ∅ X = 0 := by
  simp [count]

@[simp] theorem count_zero (S : Set ℕ) : count S 0 = 0 := by
  simp [count, intervalCount]

theorem intervalCount_le (S : Set ℕ) (a b : ℕ) :
    intervalCount S a b ≤ b + 1 - max 1 a := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Nat.card_Icc _ _)

theorem intervalCount_mono_set (hST : S ⊆ T) (a b : ℕ) :
    intervalCount S a b ≤ intervalCount T a b := by
  classical
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hn, hS⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hn, hST hS⟩

theorem intervalCount_mono_bounds (S : Set ℕ) {a b c d : ℕ}
    (hca : c ≤ a) (hbd : b ≤ d) : intervalCount S a b ≤ intervalCount S c d := by
  classical
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  exact Finset.Icc_subset_Icc (max_le_max_left 1 hca) hbd

theorem count_mono_set (hST : S ⊆ T) (X : ℕ) : count S X ≤ count T X :=
  intervalCount_mono_set hST 1 X

theorem count_mono (S : Set ℕ) : Monotone (count S) :=
  fun _ _ hXY => intervalCount_mono_bounds S le_rfl hXY

theorem count_le (S : Set ℕ) (X : ℕ) : count S X ≤ X := by
  simpa [count] using intervalCount_le S 1 X

theorem intervalCount_add_missingCount (S : Set ℕ) (a b : ℕ) :
    intervalCount S a b + missingCount S a b = b + 1 - max 1 a := by
  classical
  have he : (Finset.Icc (max 1 a) b).filter (· ∈ positiveComplement S) =
      (Finset.Icc (max 1 a) b).filter (· ∉ S) := by
    apply Finset.filter_congr
    intro n hn
    have hpos : 1 ≤ n := (le_max_left 1 a).trans (Finset.mem_Icc.mp hn).1
    simp [positiveComplement, Positives, hpos]
  unfold missingCount intervalCount
  rw [he, Finset.card_filter_add_card_filter_not, Nat.card_Icc]

theorem count_add_missingCount (S : Set ℕ) (X : ℕ) :
    count S X + missingCount S 1 X = X := by
  simpa [count] using intervalCount_add_missingCount S 1 X

theorem missingCount_eq_sub (S : Set ℕ) (a b : ℕ) :
    missingCount S a b = b + 1 - max 1 a - intervalCount S a b := by
  have := intervalCount_add_missingCount S a b
  omega

theorem missingCount_initial_eq_sub (S : Set ℕ) (X : ℕ) :
    missingCount S 1 X = X - count S X := by
  have := count_add_missingCount S X
  omega

theorem densityRatio_nonneg (S : Set ℕ) (X : ℕ) : 0 ≤ densityRatio S X := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem densityRatio_le_one (S : Set ℕ) (X : ℕ) : densityRatio S X ≤ 1 := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp [densityRatio]
  · apply (div_le_one (by positivity : (0 : ℝ) < X)).mpr
    exact_mod_cast count_le S X

theorem densityRatio_bddAbove (S : Set ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (densityRatio S) :=
  isBoundedUnder_of_eventually_le (Eventually.of_forall (densityRatio_le_one S))

theorem densityRatio_bddBelow (S : Set ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (densityRatio S) :=
  isBoundedUnder_of_eventually_le (α := ℝᵒᵈ)
    (Eventually.of_forall (densityRatio_nonneg S))

theorem lowerDensity_nonneg (S : Set ℕ) : 0 ≤ lowerDensity S :=
  le_liminf_of_le (densityRatio_bddAbove S).isCoboundedUnder_ge
    (Eventually.of_forall (densityRatio_nonneg S))

theorem lowerDensity_le_upperDensity (S : Set ℕ) : lowerDensity S ≤ upperDensity S :=
  liminf_le_limsup (densityRatio_bddAbove S) (densityRatio_bddBelow S)

theorem upperDensity_le_one (S : Set ℕ) : upperDensity S ≤ 1 :=
  limsup_le_of_le (densityRatio_bddBelow S).isCoboundedUnder_le
    (Eventually.of_forall (densityRatio_le_one S))

theorem upperDensity_nonneg (S : Set ℕ) : 0 ≤ upperDensity S :=
  (lowerDensity_nonneg S).trans (lowerDensity_le_upperDensity S)

theorem lowerDensity_le_one (S : Set ℕ) : lowerDensity S ≤ 1 :=
  (lowerDensity_le_upperDensity S).trans (upperDensity_le_one S)

end Erdos197Density

namespace Erdos197Density

open Filter
open scoped Topology

@[simp] theorem permutable_empty : Permutable ∅ := by
  refine ⟨Set.empty_subset _, id, ?_, ?_⟩
  · intro _ hx
    exact False.elim hx
  · intro _ _ _ hx
    exact False.elim hx

@[simp] theorem densityRatio_empty (X : ℕ) : densityRatio ∅ X = 0 := by
  simp [densityRatio]

@[simp] theorem upperDensity_empty : upperDensity ∅ = 0 := by
  change limsup (fun X : ℕ => (count ∅ X : ℝ) / X) atTop = 0
  simp

@[simp] theorem lowerDensity_empty : lowerDensity ∅ = 0 := by
  change liminf (fun X : ℕ => (count ∅ X : ℝ) / X) atTop = 0
  simp

theorem upperDensities_bddAbove :
    BddAbove {d : ℝ | ∃ S, Permutable S ∧ upperDensity S = d} := by
  refine ⟨1, ?_⟩
  rintro d ⟨S, _, rfl⟩
  exact upperDensity_le_one S

theorem lowerDensities_bddAbove :
    BddAbove {d : ℝ | ∃ S, Permutable S ∧ lowerDensity S = d} := by
  refine ⟨1, ?_⟩
  rintro d ⟨S, _, rfl⟩
  exact lowerDensity_le_one S

theorem Permutable.upperDensity_le_alpha {S : Set ℕ} (hS : Permutable S) :
    upperDensity S ≤ alpha :=
  le_csSup upperDensities_bddAbove ⟨S, hS, rfl⟩

theorem Permutable.lowerDensity_le_beta {S : Set ℕ} (hS : Permutable S) :
    lowerDensity S ≤ beta :=
  le_csSup lowerDensities_bddAbove ⟨S, hS, rfl⟩

theorem alpha_nonneg : 0 ≤ alpha := by
  simpa using permutable_empty.upperDensity_le_alpha

theorem beta_nonneg : 0 ≤ beta := by
  simpa using permutable_empty.lowerDensity_le_beta

theorem alpha_le_one : alpha ≤ 1 := by
  apply csSup_le (s := {d : ℝ | ∃ S, Permutable S ∧ upperDensity S = d})
  · exact ⟨0, ∅, permutable_empty, upperDensity_empty⟩
  · rintro d ⟨S, _, rfl⟩
    exact upperDensity_le_one S

theorem beta_le_one : beta ≤ 1 := by
  apply csSup_le (s := {d : ℝ | ∃ S, Permutable S ∧ lowerDensity S = d})
  · exact ⟨0, ∅, permutable_empty, lowerDensity_empty⟩
  · rintro d ⟨S, _, rfl⟩
    exact lowerDensity_le_one S

theorem HalfCountEstimate.tendsto_densityRatio {S : Set ℕ} (hS : HalfCountEstimate S) :
    Tendsto (densityRatio S) atTop (nhds (1 / 2 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := hS
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    (eventually_atTop.mpr ⟨2, fun X hX => ?_⟩) (hlog.const_div_atTop C)
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have he : densityRatio S X - 1 / 2 =
      ((count S X : ℝ) - (X : ℝ) / 2) / X := by
    unfold densityRatio
    field_simp
  rw [he, abs_div, abs_of_pos hXp]
  apply (div_le_iff₀ hXp).mpr
  calc
    |(count S X : ℝ) - (X : ℝ) / 2| ≤ C * ((X : ℝ) / Real.log X) := hC X hX
    _ = C / Real.log X * X := by ring

theorem HalfCountEstimate.upperDensity {S : Set ℕ} (hS : HalfCountEstimate S) :
    upperDensity S = 1 / 2 := hS.tendsto_densityRatio.limsup_eq

theorem HalfCountEstimate.lowerDensity {S : Set ℕ} (hS : HalfCountEstimate S) :
    lowerDensity S = 1 / 2 := hS.tendsto_densityRatio.liminf_eq

end Erdos197Density

namespace Erdos197Density

private theorem relative_residue_bound {S : Set ℕ} {C : ℝ} {X d a : ℕ}
    (hC : 0 ≤ C) (hX : 2 ≤ X) (hd : Odd d)
    (hsize : (d : ℝ) ≤ (X : ℝ) / (Real.log X) ^ 3)
    (hbound : |(residueCount S X d a : ℝ) - (X : ℝ) / (2 * d)| ≤
      C * ((X : ℝ) / (d * Real.log X) + (Real.log X) ^ 2)) :
    |(residueCount S X d a : ℝ) / ((X : ℝ) / (2 * d)) - 1| ≤
      (4 * C) / Real.log X := by
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd.pos
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hpow := (le_div_iff₀ (pow_pos hlog 3)).mp hsize
  have hbudget : (Real.log X) ^ 2 ≤ (X : ℝ) / (d * Real.log X) := by
    apply (le_div_iff₀ (mul_pos hdp hlog)).mpr
    nlinarith only [hpow]
  have hdenom : 0 < (X : ℝ) / (2 * d) := div_pos hXp (by positivity)
  rw [div_sub_one (ne_of_gt hdenom), abs_div, abs_of_pos hdenom]
  apply (div_le_iff₀ hdenom).mpr
  calc
    |(residueCount S X d a : ℝ) - (X : ℝ) / (2 * d)| ≤
        C * ((X : ℝ) / (d * Real.log X) + (Real.log X) ^ 2) := hbound
    _ ≤ C * ((X : ℝ) / (d * Real.log X) + (X : ℝ) / (d * Real.log X)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hbudget]) hC
    _ = (4 * C) / Real.log X * ((X : ℝ) / (2 * d)) := by
      field_simp
      ring

theorem relativeOddResidueEstimate_of_oddResidueEstimates {R B : Set ℕ}
    (hR : OddResidueEstimate R) (hB : OddResidueEstimate B) :
    RelativeOddResidueEstimate R B := by
  obtain ⟨CR, hCR, hR⟩ := hR
  obtain ⟨CB, hCB, hB⟩ := hB
  refine ⟨4 * (CR + CB), by positivity, ?_⟩
  intro X d a hX hd hsize S hS
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd.pos
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  apply relative_residue_bound (by positivity) hX hd hsize
  have hfactor : 0 ≤ (X : ℝ) / (d * Real.log X) + (Real.log X) ^ 2 := by positivity
  rcases Set.mem_insert_iff.mp hS with rfl | hS
  · exact (hR X d a hX hd).trans
      (mul_le_mul_of_nonneg_right (by linarith : CR ≤ CR + CB) hfactor)
  · have he : S = B := Set.mem_singleton_iff.mp hS
    subst S
    exact (hB X d a hX hd).trans
      (mul_le_mul_of_nonneg_right (by linarith : CB ≤ CR + CB) hfactor)

end Erdos197Density

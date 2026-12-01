import Erdos197Density.NumericFractions
import Erdos197Density.ResidueAsymptotics

namespace Erdos197Density

noncomputable section
open Classical Rows

/-- The actual lower-half stopping cut has uniformly balanced fair marks. -/
theorem exists_numeric_window_cut {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) {N M q : ℕ} (hN : 1 ≤ N) (hNM : 2 * N ≤ M)
    (hq : 0 < q) (hsize : 2 * q ≤ M + 1 - N) (hhalfsize : 2 * q ≤ M / 2 + 1 - N)
    (anchor : Fin (2 * q) → ℕ) (hmem : ∀ s, anchor s ∈ S)
    (hmod : ∀ s, anchor s % (2 * q) = s.val) (hsmall : ∀ s, anchor s < N)
    (hbefore : ∀ s y, N ≤ y → y ∈ S → rank (anchor s) < rank y)
    {holeBound : ℝ}
    (hholes : ∀ s : Fin q,
      (intervalResidueCount Sᶜ N M q s : ℝ) / (intervalResidueCount Positives N M q s : ℝ) ≤ holeBound)
    (hattainable : ∃ s : Fin q,
      (((Finset.Icc N (M / 2)).filter (fun y => y % q = s)).card + 2) / 3 ≤
        ((((Finset.Icc N (M / 2)).filter (fun y => y % q = s)).filter (· ∈ S))).card) :
    ∃ cut : ℕ, ∀ r < q,
      let u := 2 * ((M / 2 + 1 - N : ℕ) : ℝ) / (3 * ((M + 1 - N : ℕ) : ℝ))
      let error := 6 * (q : ℝ) / ((M + 1 - N : ℕ) : ℝ)
      u - holeBound / 2 - error ≤
          expectedResidueFraction (ofRank S rank cut N 1 (M + 1 - N)) q r ∧
        expectedResidueFraction (ofRank S rank cut N 1 (M + 1 - N)) q r ≤
          1 - u + holeBound / 2 + error := by
  let I := Finset.Icc N M
  let J := Finset.Icc N (M / 2)
  let threshold := fun s : Fin q => ((J.filter (fun y => y % q = s)).card + 2) / 3
  have hNJ : N ≤ M / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
  have hNI : N ≤ M := by omega
  have hJI : J ⊆ I := Finset.Icc_subset_Icc le_rfl (Nat.div_le_self M 2)
  have hJmass : ∀ s : Fin q,
      |(q : ℝ) * ((J.filter (fun y => y % q = s)).card : ℝ) - ((M / 2 + 1 - N : ℕ) : ℝ)| ≤ q := by
    intro s
    rw [← intervalResidueCount_positives_eq_filter hN s.isLt]
    exact intervalResidueCount_positives_error hN hNJ hq s.isLt
  have hImass : ∀ s : Fin q,
      |(q : ℝ) * ((I.filter (fun y => y % q = s)).card : ℝ) - ((M + 1 - N : ℕ) : ℝ)| ≤ q := by
    intro s
    rw [← intervalResidueCount_positives_eq_filter hN s.isLt]
    exact intervalResidueCount_positives_error hN hNI hq s.isLt
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hJpos : ∀ s : Fin q, 0 < (J.filter (fun y => y % q = s)).card := by
    intro s
    by_contra hz
    have hz' : (J.filter (fun y => y % q = s)).card = 0 := by omega
    have hm := hJmass s
    simp only [hz', Nat.cast_zero, mul_zero, zero_sub, abs_neg] at hm
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at hm
    have hs : (2 : ℝ) * q ≤ ((M / 2 + 1 - N : ℕ) : ℝ) := by exact_mod_cast hhalfsize
    linarith
  have hpositive : ∀ s : Fin q, 0 < threshold s := by
    intro s
    have hh := hJpos s
    dsimp only [threshold]
    omega
  obtain ⟨cut, hupper, win, hwin, hlower⟩ := exists_uniform_reflection_cut h I J hJI hq threshold hpositive
    hattainable (window_reflection_anchors hq anchor hmem hmod hsmall hbefore)
  refine ⟨cut, ?_⟩
  intro r hr
  let s : Fin q := ⟨(N + r) % q, Nat.mod_lt _ hq⟩
  let U := ((I.filter (fun y => y % q = s)).card : ℝ)
  let V := (((I.filter (fun y => y % q = s)).filter (· ∈ rankPrefix S rank cut)).card : ℝ)
  let H := (((I.filter (fun y => y % q = s)).filter (· ∉ S)).card : ℝ)
  have hU : 0 < U := by
    have hc := Finset.card_le_card (Finset.filter_subset_filter (fun y => y % q = s.val) hJI)
    have hp := hJpos s
    dsimp only [U]
    exact_mod_cast (lt_of_lt_of_le hp hc)
  have hL : (0 : ℝ) < ((M + 1 - N : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < M + 1 - N by omega)
  have hLhalf : ((M / 2 + 1 - N : ℕ) : ℝ) ≤ ((M + 1 - N : ℕ) : ℝ) := by
    exact_mod_cast (show M / 2 + 1 - N ≤ M + 1 - N by have := Nat.div_le_self M 2; omega)
  have hceil : (3 : ℝ) * threshold s ≤ (J.filter (fun y => y % q = s)).card + 3 := by
    have hh : 3 * threshold s ≤ (J.filter (fun y => y % q = s)).card + 3 := by dsimp only [threshold]; omega
    exact_mod_cast hh
  have hceilWin : ((J.filter (fun y => y % q = win)).card : ℝ) ≤ 3 * threshold win := by
    have hh : (J.filter (fun y => y % q = win)).card ≤ 3 * threshold win := by dsimp only [threshold]; omega
    exact_mod_cast hh
  have hUpper : V + (J.filter (fun y => y % q = s)).card ≤ U + threshold s := by
    dsimp only [V, U]
    exact_mod_cast hupper s
  have hLower : (2 : ℝ) * threshold win ≤ V + H := by
    dsimp only [V, H]
    exact_mod_cast hlower s
  have hb := fair_fraction_bounds_of_cut_length hU hL hqR
    (show (2 : ℝ) * q ≤ ((M + 1 - N : ℕ) : ℝ) by exact_mod_cast hsize)
    (Nat.cast_nonneg _) hLhalf (hImass s)
    (show ((M / 2 + 1 - N : ℕ) : ℝ) - q ≤ (q : ℝ) * (J.filter (fun y => y % q = s)).card by linarith [(abs_le.mp (hJmass s)).1])
    (show ((M / 2 + 1 - N : ℕ) : ℝ) - q ≤ (q : ℝ) * (J.filter (fun y => y % q = win)).card by linarith [(abs_le.mp (hJmass win)).1])
    hceil hceilWin hUpper hLower
  have hmodS : (N + r) % q = s.val % q := by dsimp [s]; rw [Nat.mod_mod]
  have hend : N + (M + 1 - N) - 1 = M := by omega
  have hV : intervalResidueCount (rankPrefix S rank cut) N M q (N + r) = V := by
    rw [intervalResidueCount_congr_mod _ _ _ _ hmodS, intervalResidueCount_eq_filter _ hN s.isLt]
  have hH : intervalResidueCount Sᶜ N M q (N + r) = H := by
    rw [intervalResidueCount_congr_mod _ _ _ _ hmodS, intervalResidueCount_eq_filter _ hN s.isLt]
    congr 1
  have hO : intervalResidueCount Positives N M q (N + r) = U := by
    rw [intervalResidueCount_congr_mod _ _ _ _ hmodS, intervalResidueCount_positives_eq_filter hN s.isLt]
  have hfrac : expectedResidueFraction (ofRank S rank cut N 1 (M + 1 - N)) q r = (V + H / 2) / U := by
    unfold expectedResidueFraction expectedOneCount
    rw [residueOptionCount_ofRank_true _ _ _ _ _ _ _ hN hr,
      residueOptionCount_ofRank_none _ _ _ _ _ _ _ hN hr,
      opportunityCount_interval _ _ _ _ hN hr, hend, hV, hH, hO]
  have hHbound : H / U ≤ holeBound := by
    have hh := hholes s
    rw [intervalResidueCount_eq_filter _ hN s.isLt, intervalResidueCount_positives_eq_filter hN s.isLt] at hh
    exact hh
  have hHhalf : H / (2 * U) = (H / U) / 2 := by ring
  dsimp only at hb ⊢
  rw [hfrac]
  rw [hHhalf] at hb
  constructor <;> linarith [hb.1, hb.2]

end
end Erdos197Density

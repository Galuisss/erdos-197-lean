import Erdos197Density.ResidueAsymptotics

namespace Erdos197Density

open Filter Rows
open scoped Topology
noncomputable section
open Classical

theorem intervalResidueCount_one (S : Set ℕ) (a b r : ℕ) :
    intervalResidueCount S a b 1 r = intervalCount S a b := by
  unfold intervalResidueCount
  have heq : {n ∈ S | n % 1 = r % 1} = S := by
    ext n
    simp only [Set.mem_ofPred_eq, Nat.mod_one, and_true]
  rw [heq]

theorem Rows.holeFraction_ofRank_interval (S : Set ℕ) (rank : ℕ → ℕ)
    (cut base length : ℕ) (hbase : 1 ≤ base) (hlength : 0 < length) :
    holeFraction (ofRank S rank cut base 1 length) =
      1 - (intervalCount S base (base + length - 1) : ℝ) / length := by
  let P := fun i : Fin length => base + i.val ∈ S
  have hcount : (Finset.univ.filter P).card = intervalCount S base (base + length - 1) := by
    have hh := interval_row_card S base length 1 0 hbase (by decide)
    simpa only [Nat.mod_one, and_true, true_and, intervalResidueCount_one] using hh
  have hholes : holeCount (ofRank S rank cut base 1 length) = (Finset.univ.filter (fun i => ¬ P i)).card := by
    unfold holeCount
    congr 1
    ext i
    simp [P, ofRank]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin length))) P
  rw [hcount, ← hholes, Finset.card_univ, Fintype.card_fin] at hsum
  have hsumR : (intervalCount S base (base + length - 1) : ℝ) +
      holeCount (ofRank S rank cut base 1 length) = length := by exact_mod_cast hsum
  have hne : (length : ℝ) ≠ 0 := by exact_mod_cast hlength.ne'
  unfold holeFraction
  field_simp
  linarith

theorem window_length_eq {C N : ℕ} (hC : 1 ≤ C) :
    C * N + 1 - N = (C - 1) * N + 1 := by
  have hh := Nat.sub_add_cancel hC
  have hm : C * N = (C - 1) * N + N := by nlinarith
  rw [hm]
  omega

theorem window_length_tendsto {C : ℕ} (hC : 2 ≤ C) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun i => C * N i + 1 - N i) atTop atTop := by
  apply tendsto_atTop_mono _ hN
  intro i
  have hh := Nat.mul_le_mul_right (N i) hC
  omega

theorem Rows.holeFraction_ofRank_window_tendsto {S : ℕ → Set ℕ} {N : ℕ → ℕ}
    {rank : ℕ → ℕ → ℕ} {cut : ℕ → ℕ} {C : ℕ} {v : ℝ}
    (hC : 2 ≤ C) (hN : Tendsto N atTop atTop)
    (hlim : Tendsto (fun i => windowDensityRatio (S i) C (N i)) atTop (nhds v)) :
    Tendsto (fun i => holeFraction (ofRank (S i) (rank i) (cut i) (N i) 1 (C * N i + 1 - N i)))
      atTop (nhds (1 - v)) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  apply ht.congr'
  filter_upwards [hN.eventually_ge_atTop 1] with i hi
  have hlen : 0 < C * N i + 1 - N i := by rw [window_length_eq (by omega : 1 ≤ C)]; omega
  rw [holeFraction_ofRank_interval _ _ _ _ _ hi hlen, windowDensityRatio_nat _ (by omega) hi,
    window_length_eq (by omega : 1 ≤ C)]
  have hend : N i + ((C - 1) * N i + 1) - 1 = C * N i := by
    have hh := Nat.sub_add_cancel (by omega : 1 ≤ C)
    have hm : C * N i = (C - 1) * N i + N i := by nlinarith
    omega
  rw [hend]

/-- Proper hole fractions in each row class inherit the common extremal class limit. -/
theorem Rows.residueHoleFraction_ofRank_window_tendsto {S : ℕ → Set ℕ} {N : ℕ → ℕ}
    {rank : ℕ → ℕ → ℕ} {cut : ℕ → ℕ} {C q : ℕ} {v : ℝ}
    (hC : 2 ≤ C) (hq : 0 < q) (hN : Tendsto N atTop atTop)
    (hlim : ∀ r : Fin q, Tendsto (fun i => windowResidueDensityRatio (S i) C (N i) q r)
      atTop (nhds v)) (r : Fin q) :
    Tendsto (fun i =>
      (residueOptionCount (ofRank (S i) (rank i) (cut i) (N i) 1 (C * N i + 1 - N i)) q r none : ℝ) /
        (opportunityCount (C * N i + 1 - N i) q r : ℝ)) atTop (nhds (1 - v)) := by
  let s := fun i : ℕ => (⟨(N i + r.val) % q, Nat.mod_lt _ hq⟩ : Fin q)
  have hsel := tendsto_finite_select hlim s
  have hlen := window_length_tendsto hC hN
  have hpresent : Tendsto (fun i => (q : ℝ) *
      (intervalResidueCount (S i) (N i) (C * N i) q (s i) : ℝ) /
        ((C * N i + 1 - N i : ℕ) : ℝ)) atTop (nhds v) := by
    apply hsel.congr'
    filter_upwards [hN.eventually_ge_atTop 1] with i hi
    rw [windowResidueDensityRatio_nat _ (by omega) hi, window_length_eq (by omega : 1 ≤ C)]
  have hproper := interval_missing_fraction_tendsto hq (fun i => (s i).isLt)
    (hN.eventually_ge_atTop 1) (Eventually.of_forall (fun i => by
      have hh := Nat.mul_le_mul_right (N i) (show 1 ≤ C by omega)
      simpa only [one_mul] using hh)) hlen hpresent
  apply hproper.congr'
  filter_upwards [hN.eventually_ge_atTop 1] with i hi
  have hend : N i + (C * N i + 1 - N i) - 1 = C * N i := by
    have hh : N i ≤ C * N i := by
      have hm := Nat.mul_le_mul_right (N i) (show 1 ≤ C by omega)
      simpa only [one_mul] using hm
    omega
  rw [residueOptionCount_ofRank_none _ _ _ _ _ _ _ hi r.isLt,
    opportunityCount_interval _ _ _ _ hi r.isLt, hend]
  have hmod : (N i + r.val) % q = (s i).val % q := by dsimp [s]; rw [Nat.mod_mod]
  rw [intervalResidueCount_congr_mod _ _ _ _ hmod, intervalResidueCount_congr_mod _ _ _ _ hmod]

end
end Erdos197Density

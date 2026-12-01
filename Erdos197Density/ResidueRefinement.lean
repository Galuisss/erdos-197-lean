import Erdos197Density.ResidueAsymptotics

namespace Erdos197Density

open Filter
open scoped Topology
noncomputable section
open Classical

theorem mod_refinement_iff (n q m r j : ℕ) (hq : 0 < q) (hr : r < q) :
    n % (q * m) = r + q * j ↔ n % q = r ∧ (n % (q * m)) / q = j := by
  have hbase := Nat.mod_mul_right_mod n q m
  constructor
  · intro h
    constructor
    · rw [← hbase, h]
      simp only [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_eq_of_lt hr]
    · rw [h, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr]
      simp
  · rintro ⟨hmod, hdiv⟩
    have hh := Nat.div_add_mod (n % (q * m)) q
    rw [hbase, hmod, hdiv] at hh
    omega

/-- Residue classes split exactly into their finer congruence classes. -/
theorem residue_filter_card_refinement (I : Finset ℕ) {q m r : ℕ}
    (hq : 0 < q) (hm : 0 < m) (hr : r < q) :
    (I.filter (fun n => n % q = r)).card =
      ∑ j : Fin m, (I.filter (fun n => n % (q * m) = r + q * j.val)).card := by
  let f := fun n : ℕ => (⟨n % (q * m) / q,
    (Nat.div_lt_iff_lt_mul hq).mpr (by
      simpa only [Nat.mul_comm] using Nat.mod_lt n (Nat.mul_pos hq hm))⟩ : Fin m)
  let F := I.filter (fun n => n % q = r)
  have hc := Finset.card_eq_sum_card_fiberwise (s := F) (t := (Finset.univ : Finset (Fin m)))
    (f := f) (fun _ _ => Finset.mem_univ _)
  change F.card = _
  rw [hc]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  ext n
  simp only [F, f, Finset.mem_filter, Fin.ext_iff]
  rw [mod_refinement_iff n q m r j hq hr]
  tauto

theorem intervalResidueCount_refinement (S : Set ℕ) {a b q m r : ℕ}
    (ha : 1 ≤ a) (hq : 0 < q) (hm : 0 < m) (hr : r < q) :
    intervalResidueCount S a b q r =
      ∑ j : Fin m, intervalResidueCount S a b (q * m) (r + q * j.val) := by
  have hbound : ∀ j : Fin m, r + q * j.val < q * m := by
    intro j
    have hh := Nat.mul_le_mul_left q (show j.val + 1 ≤ m by omega)
    nlinarith
  rw [intervalResidueCount_eq_filter S ha hr]
  simp_rw [intervalResidueCount_eq_filter S ha (hbound _)]
  have hh := residue_filter_card_refinement ((Finset.Icc a b).filter (· ∈ S)) hq hm hr
  simpa only [Finset.filter_comm] using hh

theorem residueCount_refinement (S : Set ℕ) {X q m r : ℕ}
    (hq : 0 < q) (hm : 0 < m) (hr : r < q) :
    residueCount S X q r = ∑ j : Fin m, residueCount S X (q * m) (r + q * j.val) :=
  intervalResidueCount_refinement S (a := 1) le_rfl hq hm hr

theorem residueDensityRatio_refinement (S : Set ℕ) {X q m r : ℕ}
    (hq : 0 < q) (hm : 0 < m) (hr : r < q) :
    residueDensityRatio S X q r =
      (∑ j : Fin m, residueDensityRatio S X (q * m) (r + q * j.val)) / m := by
  have hh : (residueCount S X q r : ℝ) =
      ∑ j : Fin m, (residueCount S X (q * m) (r + q * j.val) : ℝ) := by
    exact_mod_cast residueCount_refinement S hq hm hr
  unfold residueDensityRatio
  rw [← Finset.sum_div, ← Finset.mul_sum, hh]
  by_cases hX : X = 0
  · simp only [hX, Nat.cast_zero, div_zero, zero_div]
  · have hXR : (X : ℝ) ≠ 0 := by exact_mod_cast hX
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp

theorem initial_residue_limits_coarsen {S : ℕ → Set ℕ} {X : ℕ → ℕ} {q m : ℕ} {v : ℝ}
    (hq : 0 < q) (hm : 0 < m)
    (hlim : ∀ r : Fin (q * m), Tendsto (fun i => residueDensityRatio (S i) (X i) (q * m) r)
      atTop (nhds v)) :
    ∀ r : Fin q, Tendsto (fun i => residueDensityRatio (S i) (X i) q r) atTop (nhds v) := by
  intro r
  have hbound : ∀ j : Fin m, r.val + q * j.val < q * m := by
    intro j
    have hh := Nat.mul_le_mul_left q (show j.val + 1 ≤ m by omega)
    nlinarith [r.isLt]
  have ht := (tendsto_finsetSum (Finset.univ : Finset (Fin m))
    (fun j _ => hlim ⟨r.val + q * j.val, hbound j⟩)).div_const (m : ℝ)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show (m : ℝ) * v / m = v by field_simp] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun i => (residueDensityRatio_refinement (S i) hq hm r.isLt).symm)

theorem initial_residue_limits_of_dvd {S : ℕ → Set ℕ} {X : ℕ → ℕ} {q fine : ℕ} {v : ℝ}
    (hq : 0 < q) (hfine : 0 < fine) (hdiv : q ∣ fine)
    (hlim : ∀ r : Fin fine, Tendsto (fun i => residueDensityRatio (S i) (X i) fine r)
      atTop (nhds v)) :
    ∀ r : Fin q, Tendsto (fun i => residueDensityRatio (S i) (X i) q r) atTop (nhds v) := by
  obtain ⟨m, rfl⟩ := hdiv
  have hm : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    simp only [hm0, Nat.mul_zero] at hfine
    omega
  exact initial_residue_limits_coarsen hq hm hlim

end
end Erdos197Density

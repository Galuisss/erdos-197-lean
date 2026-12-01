import Erdos197Density.WindowSampling

/-! Boundary errors when averaging translated progression samples. -/

namespace Erdos197Density

noncomputable section
open Classical

theorem predicate_interval_count_shift (P : ℕ → Prop) [DecidablePred P] (a b s : ℕ) :
    ((Finset.Ico (a + s) (b + s)).filter P).card ≤
      ((Finset.Ico a b).filter P).card + s ∧
    ((Finset.Ico a b).filter P).card ≤
      ((Finset.Ico (a + s) (b + s)).filter P).card + s := by
  have hright : (Finset.Ico (a + s) (b + s)).filter P ⊆
      (Finset.Ico a b).filter P ∪ Finset.Ico b (b + s) := by
    intro n hn
    obtain ⟨hn, hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ico.mp hn
    by_cases hnb : n < b
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, hnb⟩, hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hn₂⟩)
  have hleft : (Finset.Ico a b).filter P ⊆
      (Finset.Ico (a + s) (b + s)).filter P ∪ Finset.Ico a (a + s) := by
    intro n hn
    obtain ⟨hn, hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ico.mp hn
    by_cases hna : n < a + s
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hn₁, hna⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hp⟩)
  have ha : (Finset.Ico a (a + s)).card = s := by rw [Nat.card_Ico]; omega
  have hb : (Finset.Ico b (b + s)).card = s := by rw [Nat.card_Ico]; omega
  have hr := Finset.card_union_le ((Finset.Ico a b).filter P) (Finset.Ico b (b + s))
  have hl := Finset.card_union_le ((Finset.Ico (a + s) (b + s)).filter P) (Finset.Ico a (a + s))
  constructor
  · exact (Finset.card_le_card hright).trans (by simpa only [hb] using hr)
  · exact (Finset.card_le_card hleft).trans (by simpa only [ha] using hl)

theorem shifted_residue_predicate_count (P : ℕ → Prop) [DecidablePred P]
    (a b q r s : ℕ) (hs : q ∣ s) :
    ((Finset.Ico a b).filter (fun x => x % q = r ∧ P (x + s))).card =
      ((Finset.Ico (a + s) (b + s)).filter (fun y => y % q = r ∧ P y)).card := by
  have hmod : ∀ x, (x + s) % q = x % q := by
    intro x
    simp only [Nat.add_mod, Nat.mod_eq_zero_of_dvd hs, add_zero, Nat.mod_mod]
  apply Finset.card_bij (fun x _ => x + s)
  · intro x hx
    obtain ⟨hx, hxr, hxp⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      by simpa only [hmod] using hxr, hxp⟩
  · intro x _hx y _hy he
    exact Nat.add_right_cancel he
  · intro y hy
    obtain ⟨hy, hyr, hyp⟩ := Finset.mem_filter.mp hy
    obtain ⟨hy₁, hy₂⟩ := Finset.mem_Ico.mp hy
    have heq : y - s + s = y := Nat.sub_add_cancel (by omega)
    refine ⟨y - s, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩, heq⟩
    · have hm := hmod (y - s)
      rw [heq, hyr] at hm
      exact hm.symm
    · simpa only [heq] using hyp

theorem sum_rowPrefixCount_residue_eq (S : Set ℕ) (rank : ℕ → ℕ)
    (cut a b q r d c u : ℕ) (hd : q ∣ d) :
    (∑ x ∈ (Finset.Ico a b).filter (fun x => x % q = r),
      rowPrefixCount S rank cut x d c u) =
    ∑ j ∈ Finset.Ico c (c + u),
      ((Finset.Ico (a + d * j) (b + d * j)).filter
        (fun y => y % q = r ∧ y ∈ S ∧ rank y < cut)).card := by
  have hdouble := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Finset.Ico a b).filter (fun x => x % q = r)) (t := Finset.Ico c (c + u))
    (fun x j => x + d * j ∈ S ∧ rank (x + d * j) < cut)
  unfold rowPrefixCount
  rw [show (∑ x ∈ (Finset.Ico a b).filter (fun x => x % q = r),
      ((Finset.Ico c (c + u)).filter
        (fun j => x + d * j ∈ S ∧ rank (x + d * j) < cut)).card) =
      ∑ j ∈ Finset.Ico c (c + u),
        ((Finset.Ico a b).filter (fun x => x % q = r ∧
          x + d * j ∈ S ∧ rank (x + d * j) < cut)).card by
    simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.filter_filter] using hdouble]
  apply Finset.sum_congr rfl
  intro j hj
  simpa only [Finset.filter_congr_decidable] using
    shifted_residue_predicate_count (fun y => y ∈ S ∧ rank y < cut) a b q r (d * j)
      (dvd_mul_of_dvd_left hd j)

/-- Averaging `u` progression positions changes the residue-prefix count by at most
the boundary contribution `d*u` per position. -/
theorem translated_row_prefix_bounds (S : Set ℕ) (rank : ℕ → ℕ)
    (cut a b q r d c u : ℕ) (hd : q ∣ d) :
    let T := (Finset.Ico a b).filter (fun x => x % q = r)
    let C := ((Finset.Ico (a + d * c) (b + d * c)).filter
      (fun y => y % q = r ∧ y ∈ S ∧ rank y < cut)).card
    (∑ x ∈ T, rowPrefixCount S rank cut x d c u) ≤ u * C + u * (d * u) ∧
      u * C ≤ (∑ x ∈ T, rowPrefixCount S rank cut x d c u) + u * (d * u) := by
  let P := fun y => y % q = r ∧ y ∈ S ∧ rank y < cut
  let C := ((Finset.Ico (a + d * c) (b + d * c)).filter P).card
  let countAt := fun j => ((Finset.Ico (a + d * j) (b + d * j)).filter P).card
  have hpoint : ∀ j ∈ Finset.Ico c (c + u),
      countAt j ≤ C + d * u ∧ C ≤ countAt j + d * u := by
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hj
    let s := d * (j - c)
    have hs : s ≤ d * u := Nat.mul_le_mul_left d (by omega)
    have hj : d * j = d * c + s := by
      dsimp [s]
      rw [← mul_add, Nat.add_sub_of_le hj₁]
    have ha : a + d * j = (a + d * c) + s := by omega
    have hb : b + d * j = (b + d * c) + s := by omega
    have hshift := predicate_interval_count_shift P (a + d * c) (b + d * c) s
    rw [← ha, ← hb] at hshift
    simpa only [countAt, C, Finset.filter_congr_decidable] using
      And.intro (hshift.1.trans (Nat.add_le_add_left hs _))
        (hshift.2.trans (Nat.add_le_add_left hs _))
  have hcard : (Finset.Ico c (c + u)).card = u := by rw [Nat.card_Ico]; omega
  have hsum₁ := Finset.sum_le_sum (fun j hj => (hpoint j hj).1)
  have hsum₂ := Finset.sum_le_sum (fun j hj => (hpoint j hj).2)
  dsimp only
  rw [sum_rowPrefixCount_residue_eq S rank cut a b q r d c u hd]
  constructor
  · simpa only [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_id, mul_add] using hsum₁
  · simpa only [Finset.sum_const, Finset.sum_add_distrib, nsmul_eq_mul, hcard, Nat.cast_id] using hsum₂

/-- A finite comparison of translated residue counts, including both boundary
and incomplete-row errors. -/
theorem sampled_residue_count_comparison {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) (H : Finset ℕ) (cut a b q r d L k c e u : ℕ)
    (hd : 0 < d) (hqd : q ∣ d) (hk : 2 ^ k ≤ L)
    (hc : Set.Ico c (c + u) ⊆ Set.Ico L (2 * L))
    (he : Set.Ico e (e + u) ⊆ Set.Ico L (2 * L))
    (hhit : ∀ x ∈ (Finset.Ico a b).filter (fun x => x % q = r),
      ∀ j, j ≤ 3 * L → x + d * j ∉ S → x + d * j ∈ H) :
    let T := (Finset.Ico a b).filter (fun x => x % q = r)
    let C := ((Finset.Ico (a + d * c) (b + d * c)).filter
      (fun y => y % q = r ∧ y ∈ S ∧ rank y < cut)).card
    let D := ((Finset.Ico (a + d * e) (b + d * e)).filter
      (fun y => y % q = r ∧ y ∈ S ∧ rank y < cut)).card
    let error := T.card * (u / (2 ^ k) + 2 ^ k) +
      u * ((3 * L + 1) * H.card) + 2 * u * (d * u)
    u * C ≤ u * D + error ∧ u * D ≤ u * C + error := by
  let T := (Finset.Ico a b).filter (fun x => x % q = r)
  have havg₁ := averaged_interval_count_difference h T (cut := cut) hd hk hc he
  have havg₂ := averaged_interval_count_difference h T (cut := cut) hd hk he hc
  have hbad := Nat.mul_le_mul_left u (incomplete_rows_le_holes S T H d L hhit)
  have htransC := translated_row_prefix_bounds S rank cut a b q r d c u hqd
  have htransD := translated_row_prefix_bounds S rank cut a b q r d e u hqd
  dsimp only at htransC htransD ⊢
  dsimp [T] at havg₁ havg₂ hbad
  rw [show 2 * u * (d * u) = 2 * (u * (d * u)) by ring]
  omega

end
end Erdos197Density

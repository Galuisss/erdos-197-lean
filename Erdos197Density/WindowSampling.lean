import Erdos197Density.Window

/-! Finite averages of complete and incomplete progression samples. -/

namespace Erdos197Density

noncomputable section
open Classical

def rowPrefixCount (S : Set ℕ) (rank : ℕ → ℕ) (cut x d a u : ℕ) : ℕ :=
  ((Finset.Ico a (a + u)).filter
    (fun j => x + d * j ∈ S ∧ rank (x + d * j) < cut)).card

def completeRow (S : Set ℕ) (x d L : ℕ) : Prop :=
  ∀ j, j ≤ 3 * L → x + d * j ∈ S

theorem rowPrefixCount_le (S : Set ℕ) (rank : ℕ → ℕ) (cut x d a u : ℕ) :
    rowPrefixCount S rank cut x d a u ≤ u := by
  exact (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Ico]; omega)

theorem completeRow_interval_count_difference {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) {x d L k a b u cut : ℕ} (hd : 0 < d)
    (hrow : completeRow S x d L) (hq : 2 ^ k ≤ L)
    (ha : Set.Ico a (a + u) ⊆ Set.Ico L (2 * L))
    (hb : Set.Ico b (b + u) ⊆ Set.Ico L (2 * L)) :
    rowPrefixCount S rank cut x d a u ≤
      rowPrefixCount S rank cut x d b u + u / (2 ^ k) + 2 ^ k := by
  have hfull : Set.Icc 0 (3 * L) ⊆ ((fun j => x + d * j) ⁻¹' S) :=
    fun _ hj => hrow _ hj.2
  have hcount : ∀ a, Set.Ico a (a + u) ⊆ Set.Ico L (2 * L) →
      rowPrefixCount S rank cut x d a u =
        ((Finset.Ico a (a + u)).filter (fun j => rank (x + d * j) < cut)).card := by
    intro a ha
    unfold rowPrefixCount
    congr 1
    apply Finset.filter_congr
    intro j hj
    have hjI := ha (by simpa using hj)
    obtain ⟨hjL, hj₂L⟩ := hjI
    have hjS := hrow j (by omega)
    simp only [hjS, true_and]
  rw [hcount a ha, hcount b hb]
  exact interior_prefix_count_difference (h.affine x d hd) hfull hq ha hb

theorem completeRow_prefix_count_difference {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) {x d L k u cut : ℕ} (hd : 0 < d)
    (hrow : completeRow S x d L) (hq : 2 ^ k ≤ L) (hu : u ≤ L) :
    rowPrefixCount S rank cut x d L u ≤
      rowPrefixCount S rank cut x d (2 * L - u) u + u / (2 ^ k) + 2 ^ k := by
  apply completeRow_interval_count_difference h hd hrow hq
  · intro j hj
    obtain ⟨hj₁, hj₂⟩ := hj
    exact ⟨hj₁, by omega⟩
  · intro j hj
    obtain ⟨hj₁, hj₂⟩ := hj
    exact ⟨by omega, by omega⟩

/-- Incomplete rows contribute at most their length to a comparison of sample means. -/
theorem averaged_interval_count_difference {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) (T : Finset ℕ) {d L k a b u cut : ℕ} (hd : 0 < d)
    (hq : 2 ^ k ≤ L) (ha : Set.Ico a (a + u) ⊆ Set.Ico L (2 * L))
    (hb : Set.Ico b (b + u) ⊆ Set.Ico L (2 * L)) :
    (∑ x ∈ T, rowPrefixCount S rank cut x d a u) ≤
      (∑ x ∈ T, rowPrefixCount S rank cut x d b u) +
        T.card * (u / (2 ^ k) + 2 ^ k) +
          u * (T.filter (fun x => ¬ completeRow S x d L)).card := by
  have hpoint : ∀ x ∈ T, rowPrefixCount S rank cut x d a u ≤
      rowPrefixCount S rank cut x d b u + (u / (2 ^ k) + 2 ^ k) +
        if completeRow S x d L then 0 else u := by
    intro x _hx
    by_cases hr : completeRow S x d L
    · simpa only [hr, ite_true, add_zero, add_assoc] using
        completeRow_interval_count_difference h hd hr hq ha hb
    · have hc := rowPrefixCount_le S rank cut x d a u
      simp only [hr, ite_false]
      exact hc.trans (Nat.le_add_left u _)
  have hsum := Finset.sum_le_sum hpoint
  simpa only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero,
    Finset.sum_const, nsmul_eq_mul, zero_add, mul_comm, Nat.cast_id, mul_add] using hsum

theorem averaged_prefix_count_difference {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) (T : Finset ℕ) {d L k u cut : ℕ} (hd : 0 < d)
    (hq : 2 ^ k ≤ L) (hu : u ≤ L) :
    (∑ x ∈ T, rowPrefixCount S rank cut x d L u) ≤
      (∑ x ∈ T, rowPrefixCount S rank cut x d (2 * L - u) u) +
        T.card * (u / (2 ^ k) + 2 ^ k) +
          u * (T.filter (fun x => ¬ completeRow S x d L)).card := by
  apply averaged_interval_count_difference h T hd hq
  · intro j hj
    obtain ⟨hj₁, hj₂⟩ := hj
    exact ⟨hj₁, by omega⟩
  · intro j hj
    obtain ⟨hj₁, hj₂⟩ := hj
    exact ⟨by omega, by omega⟩

theorem averaged_prefix_count_difference_reverse {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) (T : Finset ℕ) {d L k u cut : ℕ} (hd : 0 < d)
    (hq : 2 ^ k ≤ L) (hu : u ≤ L) :
    (∑ x ∈ T, rowPrefixCount S rank cut x d (2 * L - u) u) ≤
      (∑ x ∈ T, rowPrefixCount S rank cut x d L u) +
        T.card * (u / (2 ^ k) + 2 ^ k) +
          u * (T.filter (fun x => ¬ completeRow S x d L)).card := by
  apply averaged_interval_count_difference h T hd hq
  · intro j hj
    obtain ⟨hj₁, hj₂⟩ := hj
    exact ⟨by omega, by omega⟩
  · intro j hj
    obtain ⟨hj₁, hj₂⟩ := hj
    exact ⟨hj₁, by omega⟩

/-- Each hole can spoil at most one start at each index of a fixed-step progression. -/
theorem incomplete_rows_le_holes (S : Set ℕ) (T H : Finset ℕ) (d L : ℕ)
    (hhit : ∀ x ∈ T, ∀ j, j ≤ 3 * L → x + d * j ∉ S → x + d * j ∈ H) :
    (T.filter (fun x => ¬ completeRow S x d L)).card ≤ (3 * L + 1) * H.card := by
  have hsub : T.filter (fun x => ¬ completeRow S x d L) ⊆
      (Finset.range (3 * L + 1)).biUnion (fun j => T.filter (fun x => x + d * j ∉ S)) := by
    intro x hx
    obtain ⟨hxT, hxbad⟩ := Finset.mem_filter.mp hx
    unfold completeRow at hxbad
    push Not at hxbad
    obtain ⟨j, hj, hxj⟩ := hxbad
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hxT, hxj⟩⟩
  have hfiber : ∀ j ∈ Finset.range (3 * L + 1),
      (T.filter (fun x => x + d * j ∉ S)).card ≤ H.card := by
    intro j hj
    apply Finset.card_le_card_of_injOn (fun x => x + d * j)
    · intro x hx
      obtain ⟨hxT, hxj⟩ := Finset.mem_filter.mp hx
      exact hhit x hxT j (by have := Finset.mem_range.mp hj; omega) hxj
    · intro x _hx y _hy he
      exact Nat.add_right_cancel he
  calc
    _ ≤ ((Finset.range (3 * L + 1)).biUnion
        (fun j => T.filter (fun x => x + d * j ∉ S))).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range (3 * L + 1),
        (T.filter (fun x => x + d * j ∉ S)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (3 * L + 1), H.card := Finset.sum_le_sum hfiber
    _ = _ := by simp

theorem averaged_prefix_count_difference_holes {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) (T H : Finset ℕ) {d L k u cut : ℕ} (hd : 0 < d)
    (hq : 2 ^ k ≤ L) (hu : u ≤ L)
    (hhit : ∀ x ∈ T, ∀ j, j ≤ 3 * L → x + d * j ∉ S → x + d * j ∈ H) :
    (∑ x ∈ T, rowPrefixCount S rank cut x d L u) ≤
      (∑ x ∈ T, rowPrefixCount S rank cut x d (2 * L - u) u) +
        T.card * (u / (2 ^ k) + 2 ^ k) + u * ((3 * L + 1) * H.card) := by
  exact (averaged_prefix_count_difference h T hd hq hu).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left u (incomplete_rows_le_holes S T H d L hhit)) _)

end
end Erdos197Density

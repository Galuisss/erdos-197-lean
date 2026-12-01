import Erdos197Density.InteriorMean
import Erdos197Density.Counting

/-! Finite sampling obstructions for multiplicative windows. -/

namespace Erdos197Density

open Filter

/-- A set containing no consecutive integers misses at least half a doubling interval. -/
theorem missingCount_of_no_consecutive (S : Set ℕ)
    (hno : ∀ n, n ∈ S → n + 1 ∉ S) {N : ℕ} (hN : 1 ≤ N) :
    N ≤ 2 * missingCount S N (2 * N) := by
  classical
  let H := (Finset.Icc N (2 * N)).filter (· ∈ positiveComplement S)
  have hc : Finset.Ico N (2 * N) ⊆ H ∪ H.image Nat.pred := by
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ico.mp hn
    by_cases hns : n ∈ S
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨n + 1, ?_, by simp⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        ⟨by simp [Positives], hno n hns⟩⟩
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Icc.mpr ⟨hn₁, by omega⟩,
        ⟨by change 1 ≤ n; omega, hns⟩⟩
  have hcard : H.card = missingCount S N (2 * N) := by
    simp only [H, missingCount, intervalCount, max_eq_right hN]
  have hI : (Finset.Ico N (2 * N)).card = N := by rw [Nat.card_Ico]; omega
  calc
    N = (Finset.Ico N (2 * N)).card := hI.symm
    _ ≤ (H ∪ H.image Nat.pred).card := Finset.card_le_card hc
    _ ≤ H.card + (H.image Nat.pred).card := Finset.card_union_le _ _
    _ ≤ 2 * H.card := by have := Finset.card_image_le (s := H) (f := Nat.pred); omega
    _ = _ := by rw [hcard]

theorem exists_consecutive_of_missing_lt (S : Set ℕ) {N : ℕ} (hN : 1 ≤ N)
    (hmissing : 2 * missingCount S N (2 * N) < N) :
    ∃ n, n ∈ S ∧ n + 1 ∈ S := by
  by_contra hno
  push Not at hno
  have := missingCount_of_no_consecutive S hno hN
  omega

/-- Every element beyond a numerical bound follows both fixed anchors. -/
theorem Admissible.anchors_before_tail {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) (a b : ℕ) :
    ∃ M, ∀ x, M ≤ x → x ∈ S → rank a < rank x ∧ rank b < rank x := by
  obtain ⟨B, hB⟩ := (h.rankPrefix_finite (max (rank a) (rank b) + 1)).bddAbove
  refine ⟨B + 1, ?_⟩
  intro x hx hxS
  have hcut : max (rank a) (rank b) + 1 ≤ rank x := by
    by_contra hn
    have hm : x ∈ rankPrefix S rank (max (rank a) (rank b) + 1) := ⟨hxS, by omega⟩
    have := hB hm
    omega
  omega

/-- A nearly full window with two consecutive anchors preceding its elements. -/
structure AnchoredWindow (ratio : ℝ) (i : ℕ) where
  points : Set ℕ
  rank : ℕ → ℕ
  scale : ℕ
  anchor : ℕ
  positive : points ⊆ Positives
  admissible : Admissible points rank
  scale_lower : i + 1 ≤ scale
  anchor_size : (i + 1) * (anchor + 1) ≤ scale
  anchor_mem : anchor ∈ points
  anchor_succ_mem : anchor + 1 ∈ points
  anchors_before : ∀ x, scale ≤ x → x ∈ points →
    rank anchor < rank x ∧ rank (anchor + 1) < rank x
  missing_bound : (missingCount points scale ⌊ratio * scale⌋₊ : ℝ) <
    (scale : ℝ) / ((i : ℝ) + 4)

def NearFullWindows (ratio : ℝ) := ∀ i, AnchoredWindow ratio i

/-- Failure of a uniform density gap supplies nearly full windows whose old
consecutive anchors are negligible compared with their scales. -/
theorem nearFullWindows_of_not_window (hneg : ¬ WindowStatement) :
    ∃ ratio : ℝ, 2 < ratio ∧ Nonempty (NearFullWindows ratio) := by
  classical
  unfold WindowStatement at hneg
  push Not at hneg
  obtain ⟨ratio, hratio, hbad⟩ := hneg
  refine ⟨ratio, hratio, ?_⟩
  have hw : ∀ i, Nonempty (AnchoredWindow ratio i) := by
    intro i
    have hdenom : (0 : ℝ) < (i : ℝ) + 4 := by positivity
    obtain ⟨S, hS, hfar⟩ := hbad (1 / ((i : ℝ) + 4)) (by positivity)
    obtain ⟨N, hN, hmissing⟩ := frequently_atTop.mp hfar 1
    have hfloor : 2 * N ≤ ⌊ratio * N⌋₊ := by
      apply Nat.le_floor
      push_cast
      nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
    have hsub : missingCount S N (2 * N) ≤ missingCount S N ⌊ratio * N⌋₊ :=
      intervalCount_mono_bounds (positiveComplement S) le_rfl hfloor
    have hbound : (missingCount S N ⌊ratio * N⌋₊ : ℝ) <
        (N : ℝ) / ((i : ℝ) + 4) := by
      simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hmissing
    have hprod := (lt_div_iff₀ hdenom).mp hbound
    have hsubR : (missingCount S N (2 * N) : ℝ) ≤
        (missingCount S N ⌊ratio * N⌋₊ : ℝ) := by exact_mod_cast hsub
    have hsmallR : (2 : ℝ) * missingCount S N (2 * N) < N := by
      nlinarith [show (0 : ℝ) ≤ missingCount S N ⌊ratio * N⌋₊ from Nat.cast_nonneg _,
        mul_nonneg (show (0 : ℝ) ≤ i from Nat.cast_nonneg _)
          (show (0 : ℝ) ≤ missingCount S N ⌊ratio * N⌋₊ from Nat.cast_nonneg _),
        show (0 : ℝ) < N by exact_mod_cast hN]
    have hsmall : 2 * missingCount S N (2 * N) < N := by exact_mod_cast hsmallR
    obtain ⟨a, ha, ha₁⟩ := exists_consecutive_of_missing_lt S hN hsmall
    obtain ⟨rank, hrank⟩ := hS.2
    obtain ⟨M, hM⟩ := hrank.anchors_before_tail a (a + 1)
    obtain ⟨N', hN', hmissing'⟩ := frequently_atTop.mp hfar
      (max (i + 1) (max M ((i + 1) * (a + 1))))
    refine ⟨{
      points := S
      rank := rank
      scale := N'
      anchor := a
      positive := hS.1
      admissible := hrank
      scale_lower := by omega
      anchor_size := by omega
      anchor_mem := ha
      anchor_succ_mem := ha₁
      anchors_before := fun x hx hxS => hM x (by omega) hxS
      missing_bound := ?_
    }⟩
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hmissing'
  exact ⟨fun i => Classical.choice (hw i)⟩

/-- A finite restriction of an injective rank has a prefix of each possible size. -/
theorem Admissible.exists_prefix_card {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) (T : Finset ℕ) (hT : (T : Set ℕ) ⊆ S)
    (m : ℕ) (hm : m ≤ T.card) :
    ∃ cut, (T.filter (fun x => rank x < cut)).card = m := by
  classical
  let f := fun cut => (T.filter (fun x => rank x < cut)).card
  have hstep : ∀ cut, f (cut + 1) ≤ f cut + 1 := by
    intro cut
    have hsub : T.filter (fun x => rank x < cut + 1) ⊆
        T.filter (fun x => rank x < cut) ∪ T.filter (fun x => rank x = cut) := by
      intro x hx
      obtain ⟨hxT, hxc⟩ := Finset.mem_filter.mp hx
      by_cases hc : rank x < cut
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxT, hc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxT, by omega⟩)
    have hone : (T.filter (fun x => rank x = cut)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨hxT, hxr⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyT, hyr⟩ := Finset.mem_filter.mp hy
      exact h.inj (hT hxT) (hT hyT) (hxr.trans hyr.symm)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hone _))
  have hex : ∃ cut, m ≤ f cut := by
    refine ⟨T.sup rank + 1, ?_⟩
    have he : T.filter (fun x => rank x < T.sup rank + 1) = T := by
      apply Finset.filter_true_of_mem
      intro x hx
      have := Finset.le_sup (f := rank) hx
      omega
    simpa only [f, he] using hm
  let cut := Nat.find hex
  have hspec : m ≤ f cut := Nat.find_spec hex
  refine ⟨cut, ?_⟩
  change f cut = m
  by_cases hc : cut = 0
  · have hfzero : f 0 = 0 := by simp [f]
    rw [hc, hfzero] at hspec ⊢
    omega
  · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hc
    have hprev : f t < m := by
      have hn := Nat.find_min hex (show t < Nat.find hex from by dsimp [cut] at ht; omega)
      omega
    have hs := hstep t
    rw [ht] at hspec ⊢
    rw [Nat.succ_eq_add_one] at hspec ⊢
    omega

/-- Every prefix on a complete 301-term progression has a large centred second
moment on one of the two parity samples in its middle 100 positions. -/
theorem interior_parity_second_moment {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) (hfull : Set.Icc 0 300 ⊆ S) (cut : ℕ) :
    (25 : ℝ) ^ 2 ≤
      ((((Finset.Ico 100 200).filter (fun i => Even i ∧ rank i < cut)).card : ℝ) - 25) ^ 2 +
      ((((Finset.Ico 100 200).filter (fun i => Odd i ∧ rank i < cut)).card : ℝ) - 25) ^ 2 := by
  have hecard : ((Finset.Ico 100 200).filter Even).card = 50 := by decide
  have hocard : ((Finset.Ico 100 200).filter Odd).card = 50 := by decide
  have hbound := interior_prefix_parity h (L := 100) (by omega) hfull cut
  rcases hbound with hefull | hofull | heempty | hoempty
  · have he : (Finset.Ico 100 200).filter (fun i => Even i ∧ rank i < cut) =
        (Finset.Ico 100 200).filter Even := by
      apply Finset.filter_congr
      intro i hi
      exact ⟨And.left, fun he => ⟨he, hefull i (by simpa using hi) he⟩⟩
    rw [he, hecard]
    norm_num only [Nat.cast_ofNat, show (50 : ℝ) - 25 = 25 by norm_num]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · have ho : (Finset.Ico 100 200).filter (fun i => Odd i ∧ rank i < cut) =
        (Finset.Ico 100 200).filter Odd := by
      apply Finset.filter_congr
      intro i hi
      exact ⟨And.left, fun ho => ⟨ho, hofull i (by simpa using hi) ho⟩⟩
    rw [ho, hocard]
    norm_num only [Nat.cast_ofNat, show (50 : ℝ) - 25 = 25 by norm_num]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · have he : (Finset.Ico 100 200).filter (fun i => Even i ∧ rank i < cut) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i hi he
      have := heempty i (by simpa using hi) he.1
      omega
    rw [he]
    simp only [Finset.card_empty, Nat.cast_zero, zero_sub, neg_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · have ho : (Finset.Ico 100 200).filter (fun i => Odd i ∧ rank i < cut) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i hi ho
      have := hoempty i (by simpa using hi) ho.1
      omega
    rw [ho]
    simp only [Finset.card_empty, Nat.cast_zero, zero_sub, neg_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- The same second-moment obstruction along an arbitrary present progression. -/
theorem progression_parity_second_moment {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) (a d : ℕ) (hd : 0 < d)
    (hfull : ∀ i, i ≤ 300 → a + d * i ∈ S) (cut : ℕ) :
    (25 : ℝ) ^ 2 ≤
      ((((Finset.Ico 100 200).filter
        (fun i => Even i ∧ rank (a + d * i) < cut)).card : ℝ) - 25) ^ 2 +
      ((((Finset.Ico 100 200).filter
        (fun i => Odd i ∧ rank (a + d * i) < cut)).card : ℝ) - 25) ^ 2 := by
  exact interior_parity_second_moment (h.affine a d hd)
    (fun _ hi => hfull _ hi.2) cut

end Erdos197Density

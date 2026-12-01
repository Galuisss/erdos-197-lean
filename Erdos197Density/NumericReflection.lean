import Erdos197Density.StoppingCuts
import Erdos197Density.IntervalRows
import Erdos197Density.ExtremalAnchors

namespace Erdos197Density

noncomputable section
open Classical

/-- A prefix reflected through an earlier anchor gives visited targets or holes. -/
theorem Admissible.reflection_card_le {S : Set ℕ} {rank : ℕ → ℕ} (h : Admissible S rank)
    {cut a : ℕ} (ha : a ∈ S) (Y Z : Finset ℕ)
    (hY : ∀ y ∈ Y, y ∈ rankPrefix S rank cut)
    (hbefore : ∀ y ∈ Y, a < y ∧ rank a < rank y)
    (himage : ∀ y ∈ Y, 2 * y - a ∈ Z) :
    Y.card ≤ (Z.filter (· ∈ rankPrefix S rank cut)).card + (Z.filter (· ∉ S)).card := by
  have hinj : Set.InjOn (fun y : ℕ => 2 * y - a) Y := by
    intro y hy z hz he
    have hyA := (hbefore y hy).1
    have hzA := (hbefore z hz).1
    dsimp only at he
    omega
  have hsub : Y.image (fun y => 2 * y - a) ⊆
      Z.filter (· ∈ rankPrefix S rank cut) ∪ Z.filter (· ∉ S) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    by_cases hzS : 2 * y - a ∈ S
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨himage y hy, ?_⟩
      have hyA := (hbefore y hy).1
      exact h.reflection_prefix ha (hY y hy) hzS hyA (by omega) (hbefore y hy).2
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨himage y hy, hzS⟩)
  calc
    Y.card = (Y.image (fun y => 2 * y - a)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Z.filter (· ∈ rankPrefix S rank cut) ∪ Z.filter (· ∉ S)).card := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _

/-- A local prefix upper bound leaves all other points of that local interval unvisited. -/
theorem filter_card_add_le_of_subset {I J : Finset ℕ} (hJI : J ⊆ I) (P : ℕ → Prop)
    {threshold : ℕ} (hcount : (J.filter P).card ≤ threshold) :
    (I.filter P).card + J.card ≤ I.card + threshold := by
  have hunion : I.filter P ∪ J ⊆ I := Finset.union_subset (Finset.filter_subset _ _) hJI
  have hinter : I.filter P ∩ J = J.filter P := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨_, hp⟩, hxJ⟩
      exact ⟨hxJ, hp⟩
    · rintro ⟨hxJ, hp⟩
      exact ⟨⟨hJI hxJ, hp⟩, hxJ⟩
  have hu := Finset.card_le_card hunion
  have hh := Finset.card_union_add_card_inter (I.filter P) J
  rw [hinter] at hh
  omega

theorem mod_doubling_iff (i q r : ℕ) (hq : 0 < q) (hr : r < q) :
    i % q = r ↔ i % (2 * q) = r ∨ i % (2 * q) = r + q := by
  have hbase := Nat.mod_mul_left_mod i 2 q
  constructor
  · intro hi
    have hlt := Nat.mod_lt i (show 0 < 2 * q by omega)
    have hdiv : i % (2 * q) / q < 2 :=
      (Nat.div_lt_iff_lt_mul hq).mpr (by simpa only [Nat.mul_comm] using hlt)
    have hsum := Nat.mod_add_div (i % (2 * q)) q
    rw [hbase, hi] at hsum
    have h01 : ∀ k : ℕ, k < 2 → k = 0 ∨ k = 1 := by
      intro k hk
      omega
    rcases h01 _ hdiv with he | he
    · left
      simpa only [he, Nat.mul_zero, Nat.add_zero] using hsum.symm
    · right
      simpa only [he, Nat.mul_one] using hsum.symm
  · intro hi
    rw [← hbase]
    rcases hi with he | he
    · rw [he, Nat.mod_eq_of_lt hr]
    · rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

theorem residue_filter_card_children (I : Finset ℕ) {q r : ℕ} (hq : 0 < q) (hr : r < q) :
    (I.filter (fun n => n % q = r)).card =
      (I.filter (fun n => n % (2 * q) = r)).card +
      (I.filter (fun n => n % (2 * q) = r + q)).card := by
  have heq : I.filter (fun n => n % q = r) =
      I.filter (fun n => n % (2 * q) = r) ∪ I.filter (fun n => n % (2 * q) = r + q) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union, mod_doubling_iff n q r hq hr]
    tauto
  rw [heq]
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro n hn hm
  have h₁ := (Finset.mem_filter.mp hn).2
  have h₂ := (Finset.mem_filter.mp hm).2
  omega

theorem residue_filter_card_children_with (I : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    {q r : ℕ} (hq : 0 < q) (hr : r < q) :
    ((I.filter (fun n => n % q = r)).filter P).card =
      ((I.filter (fun n => n % (2 * q) = r)).filter P).card +
      ((I.filter (fun n => n % (2 * q) = r + q)).filter P).card := by
  have hh := residue_filter_card_children (I.filter P) hq hr
  simpa only [Finset.filter_filter, and_comm] using hh

/-- The first local threshold and the old-anchor reflections give both sides of the cut. -/
theorem exists_uniform_reflection_cut {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) (I J : Finset ℕ) (hJI : J ⊆ I)
    {q : ℕ} (hq : 0 < q) (threshold : Fin q → ℕ)
    (hpositive : ∀ r, 0 < threshold r)
    (hattainable : ∃ r : Fin q,
      threshold r ≤ ((J.filter (fun y => y % q = r)).filter (· ∈ S)).card)
    (hanchors : ∀ r : Fin q, ∀ t : Fin (2 * q), ∃ a ∈ S,
      ∀ y ∈ J, y % q = r → y ∈ S →
        a < y ∧ rank a < rank y ∧ 2 * y - a ∈ I ∧ (2 * y - a) % (2 * q) = t) :
    ∃ cut : ℕ,
      (∀ r : Fin q,
        ((I.filter (fun n => n % q = r)).filter (· ∈ rankPrefix S rank cut)).card +
          (J.filter (fun n => n % q = r)).card ≤
        (I.filter (fun n => n % q = r)).card + threshold r) ∧
      ∃ r : Fin q,
        ((J.filter (fun n => n % q = r)).filter (· ∈ rankPrefix S rank cut)).card = threshold r ∧
        ∀ s : Fin q, 2 * threshold r ≤
          ((I.filter (fun n => n % q = s)).filter (· ∈ rankPrefix S rank cut)).card +
          ((I.filter (fun n => n % q = s)).filter (· ∉ S)).card := by
  let F := fun r : Fin q => (J.filter (fun y => y % q = r)).filter (· ∈ S)
  have hF : ∀ r, Set.InjOn rank (F r : Set ℕ) := by
    intro r x hx y hy heq
    exact h.inj (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 heq
  obtain ⟨cut, _, _, hu, r, hr⟩ := exists_first_rank_cut F rank hF threshold hpositive hattainable
  have hcard : ∀ s : Fin q, ((F s).filter (fun n => rank n < cut)).card =
      ((J.filter (fun n => n % q = s)).filter (· ∈ rankPrefix S rank cut)).card := by
    intro s
    congr 1
    ext n
    constructor
    · intro hn
      obtain ⟨hnF, hncut⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnJ, hnS⟩ := Finset.mem_filter.mp hnF
      exact Finset.mem_filter.mpr ⟨hnJ, hnS, hncut⟩
    · intro hn
      obtain ⟨hnJ, hnS, hncut⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hnJ, hnS⟩, hncut⟩
  have hlocal : ∀ s : Fin q,
      ((J.filter (fun n => n % q = s)).filter (· ∈ rankPrefix S rank cut)).card ≤ threshold s := by
    intro s
    rw [← hcard]
    exact hu s
  refine ⟨cut, ?_, r, (hcard r).symm.trans hr, ?_⟩
  · intro s
    exact filter_card_add_le_of_subset (Finset.filter_subset_filter _ hJI) _ (hlocal s)
  · let Y := (J.filter (fun n => n % q = r)).filter (· ∈ rankPrefix S rank cut)
    have hYcard : Y.card = threshold r := (hcard r).symm.trans hr
    have ht : ∀ t : Fin (2 * q), threshold r ≤
        ((I.filter (fun n => n % (2 * q) = t)).filter (· ∈ rankPrefix S rank cut)).card +
        ((I.filter (fun n => n % (2 * q) = t)).filter (· ∉ S)).card := by
      intro t
      obtain ⟨a, ha, hA⟩ := hanchors r t
      have hY : ∀ y ∈ Y, y ∈ rankPrefix S rank cut := fun y hy => (Finset.mem_filter.mp hy).2
      have hsource : ∀ y ∈ Y, y ∈ J ∧ y % q = r := by
        intro y hy
        exact Finset.mem_filter.mp (Finset.mem_filter.mp hy).1
      have hb : ∀ y ∈ Y, a < y ∧ rank a < rank y := by
        intro y hy
        have hh := hA y (hsource y hy).1 (hsource y hy).2 (hY y hy).1
        exact ⟨hh.1, hh.2.1⟩
      have him : ∀ y ∈ Y, 2 * y - a ∈ I.filter (fun n => n % (2 * q) = t) := by
        intro y hy
        have hh := hA y (hsource y hy).1 (hsource y hy).2 (hY y hy).1
        exact Finset.mem_filter.mpr hh.2.2
      rw [← hYcard]
      exact h.reflection_card_le ha Y _ hY hb him
    intro s
    have hs₀ := ht ⟨s.val, by omega⟩
    have hs₁ := ht ⟨s.val + q, by omega⟩
    have hv := residue_filter_card_children_with I (fun n => n ∈ rankPrefix S rank cut) hq s.isLt
    have hh := residue_filter_card_children_with I (fun n => n ∉ S) hq s.isLt
    dsimp only at hs₀ hs₁
    omega

/-- All old residue anchors supply the reflection hypotheses on a lower half-window. -/
theorem window_reflection_anchors {S : Set ℕ} {rank : ℕ → ℕ} {N M q : ℕ}
    (hq : 0 < q) (anchor : Fin (2 * q) → ℕ)
    (hmem : ∀ s, anchor s ∈ S) (hmod : ∀ s, anchor s % (2 * q) = s.val)
    (hsmall : ∀ s, anchor s < N)
    (hbefore : ∀ s y, N ≤ y → y ∈ S → rank (anchor s) < rank y) :
    ∀ r : Fin q, ∀ t : Fin (2 * q), ∃ a ∈ S,
      ∀ y ∈ Finset.Icc N (M / 2), y % q = r → y ∈ S →
        a < y ∧ rank a < rank y ∧ 2 * y - a ∈ Finset.Icc N M ∧
          (2 * y - a) % (2 * q) = t := by
  letI : NeZero (2 * q) := ⟨by omega⟩
  intro r t
  let z : ZMod (2 * q) := 2 * (r.val : ZMod (2 * q)) - (t.val : ZMod (2 * q))
  let s : Fin (2 * q) := ⟨z.val, ZMod.val_lt z⟩
  have haCast : (anchor s : ZMod (2 * q)) = z := by
    rw [← ZMod.natCast_mod (anchor s) (2 * q), hmod]
    exact ZMod.natCast_zmod_val z
  refine ⟨anchor s, hmem s, ?_⟩
  intro y hy hyr hyS
  obtain ⟨hyN, hyHalf⟩ := Finset.mem_Icc.mp hy
  have hay := (hsmall s).trans_le hyN
  have ha2y : anchor s ≤ 2 * y := by omega
  have hyM : 2 * y ≤ M := by
    have hh := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hyHalf
    omega
  have hzI : 2 * y - anchor s ∈ Finset.Icc N M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hyrep := Nat.div_add_mod y q
  rw [hyr] at hyrep
  have hdouble : 2 * y = (2 * q) * (y / q) + 2 * r.val := by nlinarith
  have hzCast : ((2 * y - anchor s : ℕ) : ZMod (2 * q)) = (t.val : ZMod (2 * q)) := by
    rw [Nat.cast_sub ha2y, hdouble, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, zero_add, haCast]
    dsimp only [z]
    push_cast
    ring
  have hval := congrArg ZMod.val hzCast
  have hzmod : (2 * y - anchor s) % (2 * q) = t.val := by
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt t.isLt] using hval
  exact ⟨hay, hbefore s y hyN hyS, hzI, hzmod⟩

end
end Erdos197Density

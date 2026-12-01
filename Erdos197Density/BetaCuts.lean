import Erdos197Density.NumericReflection
import Erdos197Density.PairCountFractions
import Erdos197Density.MirrorEnvelope
import Erdos197Density.ResidueAsymptotics
import Erdos197Density.NumericCuts

/-! Genuine doubling-window cuts for the lower-density bound. -/

namespace Erdos197Density

open Filter
open scoped Topology BigOperators
noncomputable section
open Classical

theorem frequently_nondecreasing_step (f : ℕ → ℕ) :
    ∃ᶠ k in atTop, f k ≤ f (k + 1) := by
  change ¬ ∀ᶠ k in atTop, ¬ f k ≤ f (k + 1)
  intro hbad
  obtain ⟨K, hK⟩ := eventually_atTop.mp hbad
  have hanti : StrictAnti (fun n => f (K + n)) := by
    apply strictAnti_nat_of_succ_lt
    intro n
    have hh := hK (K + n) (by omega)
    simpa only [Nat.add_assoc] using lt_of_not_ge hh
  exact not_strictAnti_of_wellFoundedLT _ hanti

theorem doublingScale_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (doublingScale c) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop hc
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))

theorem doublingScale_step {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    2 * doublingScale c k ≤ doublingScale c (k + 1) ∧
      doublingScale c (k + 1) ≤ 2 * doublingScale c k + 1 := by
  have hnonneg : 0 ≤ c * (2 : ℝ) ^ k := mul_nonneg hc (by positivity)
  have hstep : c * (2 : ℝ) ^ (k + 1) = 2 * (c * 2 ^ k) := by rw [pow_succ]; ring
  have hfloor := Nat.floor_le hnonneg
  have hupper := Nat.lt_floor_add_one (c * (2 : ℝ) ^ k)
  unfold doublingScale
  rw [hstep]
  constructor
  · apply Nat.le_floor
    push_cast
    linarith
  · have hh := Nat.floor_le (show 0 ≤ 2 * (c * (2 : ℝ) ^ k) by positivity)
    have hbound : (⌊2 * (c * (2 : ℝ) ^ k)⌋₊ : ℝ) < (2 * ⌊c * 2 ^ k⌋₊ + 2 : ℕ) := by
      push_cast
      linarith
    have hnat : ⌊2 * (c * (2 : ℝ) ^ k)⌋₊ < 2 * ⌊c * 2 ^ k⌋₊ + 2 := by exact_mod_cast hbound
    omega

namespace BetaCuts

def shiftedSet (S : Set ℕ) : Set ℕ := {n | n + 1 ∈ S}
def shiftedRank (rank : ℕ → ℕ) (n : ℕ) : ℕ := rank (n + 1)

theorem admissible_shifted {S : Set ℕ} {rank : ℕ → ℕ} (h : Admissible S rank) :
    Admissible (shiftedSet S) (shiftedRank rank) := by
  change Admissible ((fun n => n + 1) ⁻¹' S) (fun n => rank (n + 1))
  simpa only [one_mul, Nat.add_comm] using h.affine 1 1 (by decide)

theorem shifted_row (S : Set ℕ) (rank : ℕ → ℕ) (cut X : ℕ) :
    Rows.ofRank (shiftedSet S) (shiftedRank rank) cut 0 1 X = Rows.ofRank S rank cut 1 1 X := by
  funext i
  simp only [Rows.ofRank, shiftedSet, shiftedRank, zero_add, one_mul, Set.mem_ofPred_eq, Nat.add_comm]

def emptyClass (T : Set ℕ) (q r : ℕ) : Prop := ¬ ∃ a ∈ T, a % q = r

def emptyChildren (T : Set ℕ) (q : ℕ) (r : Fin q) : ℕ :=
  (if emptyClass T (2 * q) r then 1 else 0) + (if emptyClass T (2 * q) (r + q) then 1 else 0)

theorem emptyChildren_le_two (T : Set ℕ) (q : ℕ) (r : Fin q) : emptyChildren T q r ≤ 2 := by
  unfold emptyChildren
  split_ifs <;> norm_num

private def mirrorIndex (q : ℕ) [NeZero q] (r j : Fin q) : Fin q :=
  ⟨(2 * (r.val : ZMod q) - (j.val : ZMod q)).val, ZMod.val_lt _⟩

private theorem mirrorIndex_involutive (q : ℕ) [NeZero q] (r : Fin q) :
    Function.Involutive (mirrorIndex q r) := by
  intro j
  apply Fin.ext
  change (2 * (r.val : ZMod q) -
    (((2 * (r.val : ZMod q) - (j.val : ZMod q)).val : ℕ) : ZMod q)).val = j.val
  rw [ZMod.natCast_zmod_val, show (2 * (r.val : ZMod q) - (2 * r.val - j.val)) = j.val by ring,
    ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]

def mirrorPerm (q : ℕ) [NeZero q] (r : Fin q) : Fin q ≃ Fin q :=
  (mirrorIndex_involutive q r).toPerm (mirrorIndex q r)

theorem mirrorPerm_involution (q : ℕ) [NeZero q] (r : Fin q) :
    ∀ j, mirrorPerm q r (mirrorPerm q r j) = j := mirrorIndex_involutive q r

theorem mirrorPerm_cast (q : ℕ) [NeZero q] (r j : Fin q) :
    ((mirrorPerm q r j).val : ZMod q) = 2 * (r.val : ZMod q) - (j.val : ZMod q) :=
  ZMod.natCast_zmod_val _

theorem reflected_child_sum {M : Type*} [AddCommMonoid M] (q : ℕ) [NeZero q]
    (r j : Fin q) (C : ZMod (2 * q) → M) :
    C (2 * (r.val : ZMod (2 * q)) - j.val) +
      C (2 * (r.val : ZMod (2 * q)) - ((j.val : ZMod (2 * q)) + q)) =
      C ((mirrorPerm q r j).val : ZMod (2 * q)) +
        C (((mirrorPerm q r j).val : ZMod (2 * q)) + q) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  letI : NeZero (2 * q) := ⟨by omega⟩
  let z : ZMod (2 * q) := 2 * (r.val : ZMod (2 * q)) - j.val
  let π : ZMod (2 * q) →+* ZMod q := ZMod.castHom (dvd_mul_left q 2) (ZMod q)
  have hproject : (z.val : ZMod q) = ((mirrorPerm q r j).val : ZMod q) := by
    rw [mirrorPerm_cast]
    calc
      _ = π (z.val : ZMod (2 * q)) := by simp only [map_natCast]
      _ = π z := by rw [ZMod.natCast_zmod_val]
      _ = _ := by simp only [z, map_sub, map_mul, map_ofNat, map_natCast]
  have hmod : z.val % q = (mirrorPerm q r j).val := by
    have hh := congrArg ZMod.val hproject
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mirrorPerm q r j).isLt] using hh
  have hzbound := ZMod.val_lt z
  have hcases := (mod_doubling_iff z.val q (mirrorPerm q r j).val hq (mirrorPerm q r j).isLt).mp hmod
  rw [Nat.mod_eq_of_lt hzbound] at hcases
  have hqdouble : (q : ZMod (2 * q)) + q = 0 := by
    calc
      _ = ((2 * q : ℕ) : ZMod (2 * q)) := by push_cast; ring
      _ = 0 := ZMod.natCast_self _
  have hneg : -(q : ZMod (2 * q)) = q := by linear_combination -hqdouble
  have hsecond : 2 * (r.val : ZMod (2 * q)) - ((j.val : ZMod (2 * q)) + q) = z - q := by
    dsimp [z]
    ring
  rcases hcases with he | he
  · have hz : z = ((mirrorPerm q r j).val : ZMod (2 * q)) := by
      calc
        z = (z.val : ZMod (2 * q)) := (ZMod.natCast_zmod_val z).symm
        _ = _ := by rw [he]
    change C z + C _ = _
    rw [hsecond, hz, sub_eq_add_neg, hneg]
  · have hz : z = ((mirrorPerm q r j).val : ZMod (2 * q)) + q := by
      calc
        z = (z.val : ZMod (2 * q)) := (ZMod.natCast_zmod_val z).symm
        _ = _ := by rw [he, Nat.cast_add]
    change C z + C _ = _
    rw [hsecond, hz, add_sub_cancel_right, add_comm]

def classPoints (X q r : ℕ) : Finset ℕ := (Finset.range X).filter (fun n => n % q = r)

private theorem range_fin_filter_card (X : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range X).filter P).card = (Finset.univ.filter (fun i : Fin X => P i.val)).card := by
  simp only [Finset.card_filter]
  exact (Fin.sum_univ_eq_sum_range (fun i => if P i then 1 else 0) X).symm

theorem classPoints_card (X q r : ℕ) :
    (classPoints X q r).card = Rows.opportunityCount X q r :=
  range_fin_filter_card X (fun n => n % q = r)

theorem classPoints_optionCount (T : Set ℕ) (rank : ℕ → ℕ) (cut X q r : ℕ) :
    ((classPoints X q r).filter (· ∈ rankPrefix T rank cut)).card =
      Rows.residueOptionCount (Rows.ofRank T rank cut 0 1 X) q r (some true) := by
  rw [classPoints, Finset.filter_filter, range_fin_filter_card]
  unfold Rows.residueOptionCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp [Rows.ofRank, rankPrefix]

theorem classPoints_holeCount (T : Set ℕ) (rank : ℕ → ℕ) (cut X q r : ℕ) :
    ((classPoints X q r).filter (· ∉ T)).card =
      Rows.residueOptionCount (Rows.ofRank T rank cut 0 1 X) q r none := by
  rw [classPoints, Finset.filter_filter, range_fin_filter_card]
  unfold Rows.residueOptionCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp [Rows.ofRank]

theorem range_shift_card (S : Set ℕ) (X : ℕ) :
    ((Finset.range X).filter (fun n => n + 1 ∈ S)).card = intervalCount S 1 X := by
  unfold intervalCount
  rw [max_self]
  apply Finset.card_bij (fun n _ => n + 1)
  · intro n hn
    obtain ⟨hnX, hnS⟩ := Finset.mem_filter.mp hn
    have hnlt := Finset.mem_range.mp hnX
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnS⟩
  · intro n hn m hm hnm
    omega
  · intro n hn
    obtain ⟨hnX, hnS⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnpos, hnle⟩ := Finset.mem_Icc.mp hnX
    refine ⟨n - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    simpa only [Nat.sub_add_cancel hnpos] using hnS

theorem shifted_holeCount (S : Set ℕ) (rank : ℕ → ℕ) (cut X : ℕ) :
    Rows.holeCount (Rows.ofRank (shiftedSet S) (shiftedRank rank) cut 0 1 X) = missingCount S 1 X := by
  have hrow : Rows.holeCount (Rows.ofRank (shiftedSet S) (shiftedRank rank) cut 0 1 X) =
      ((Finset.range X).filter (fun n => n + 1 ∈ positiveComplement S)).card := by
    rw [range_fin_filter_card]
    unfold Rows.holeCount
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp [Rows.ofRank, shiftedSet, positiveComplement, Positives]
  rw [hrow, range_shift_card]
  rfl

theorem shifted_occupied_add_holes (S : Set ℕ) (X : ℕ) :
    ((Finset.range X).filter (· ∈ shiftedSet S)).card + missingCount S 1 X = X := by
  have hshift : ((Finset.range X).filter (· ∈ shiftedSet S)).card = count S X :=
    range_shift_card S X
  rw [hshift]
  exact count_add_missingCount S X

theorem opportunityCount_tendsto {X : ℕ → ℕ} (hX : Tendsto X atTop atTop)
    (q : ℕ) (hq : 0 < q) (r : ℕ → Fin q) :
    Tendsto (fun i => Rows.opportunityCount (X i) q (r i)) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [hX.eventually_ge_atTop (q * (M + 1))] with i hi
  have hN : q * M + q ≤ X i := by nlinarith only [hi]
  have hrX : (r i).val < X i := by have := (r i).isLt; nlinarith
  rw [Rows.opportunityCount_eq (X i) q (r i) hq (r i).isLt, if_pos hrX]
  have hdiv : M ≤ (X i - 1 - (r i).val) / q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    have := (r i).isLt
    rw [Nat.mul_comm M q]
    omega
  omega

theorem reflection_mod {q a y : ℕ} (hq : 0 < q) (r : Fin q) (t : Fin (2 * q))
    (hay : a ≤ 2 * y) (hyr : y % q = r.val)
    (hamod : a % (2 * q) = (2 * (r.val : ZMod (2 * q)) - t.val).val) :
    (2 * y - a) % (2 * q) = t.val := by
  letI : NeZero (2 * q) := ⟨by omega⟩
  have haCast : (a : ZMod (2 * q)) = 2 * (r.val : ZMod (2 * q)) - t.val := by
    rw [← ZMod.natCast_mod a (2 * q), hamod, ZMod.natCast_zmod_val]
  have hyrep := Nat.div_add_mod y q
  rw [hyr] at hyrep
  have hdouble : 2 * y = (2 * q) * (y / q) + 2 * r.val := by nlinarith only [hyrep]
  have hzCast : ((2 * y - a : ℕ) : ZMod (2 * q)) = (t.val : ZMod (2 * q)) := by
    rw [Nat.cast_sub hay, hdouble, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, haCast]
    push_cast
    ring
  have hval := congrArg ZMod.val hzCast
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt t.isLt] using hval

theorem sum_classPoints_filter (T : Set ℕ) (X q : ℕ) (hq : 0 < q) :
    (∑ r : Fin q, ((classPoints X q r).filter (· ∈ T)).card) =
      ((Finset.range X).filter (· ∈ T)).card := by
  let F := (Finset.range X).filter (· ∈ T)
  let f := fun n : ℕ => (⟨n % q, Nat.mod_lt n hq⟩ : Fin q)
  have hh := Finset.card_eq_sum_card_fiberwise (s := F) (t := Finset.univ) (f := f)
    (fun _ _ => Finset.mem_univ _)
  rw [hh]
  apply Finset.sum_congr rfl
  intro r hr
  congr 1
  ext n
  simp only [classPoints, F, f, Finset.mem_filter, Fin.ext_iff]
  tauto

theorem exists_half_cut {T : Set ℕ} {rank : ℕ → ℕ} (h : Admissible T rank)
    (X q : ℕ) (hq : 0 < q) (hoccupied : X < 2 * ((Finset.range X).filter (· ∈ T)).card) :
    ∃ cut : ℕ, 0 < cut ∧
      (∀ r : Fin q, ((classPoints X q r).filter (· ∈ rankPrefix T rank cut)).card ≤
        Rows.opportunityCount X q r / 2 + 1) ∧
      ∃ r : Fin q, ((classPoints X q r).filter (· ∈ rankPrefix T rank cut)).card =
        Rows.opportunityCount X q r / 2 + 1 := by
  let F := fun r : Fin q => (classPoints X q r).filter (· ∈ T)
  let threshold := fun r : Fin q => Rows.opportunityCount X q r / 2 + 1
  have hrank : ∀ r, Set.InjOn rank (F r : Set ℕ) := by
    intro r x hx y hy he
    exact h.inj (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 he
  have hattain : ∃ r, threshold r ≤ (F r).card := by
    by_contra hnone
    have hsmall : ∀ r : Fin q, 2 * (F r).card ≤ Rows.opportunityCount X q r := by
      intro r
      have hh : (F r).card < threshold r := lt_of_not_ge (fun hh => hnone ⟨r, hh⟩)
      have hdiv := Nat.div_mul_le_self (Rows.opportunityCount X q r) 2
      dsimp [threshold] at hh
      omega
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hsmall r)
    rw [← Finset.mul_sum] at hsum
    have hcards : (∑ r : Fin q, (F r).card) = ((Finset.range X).filter (· ∈ T)).card :=
      sum_classPoints_filter T X q hq
    rw [hcards] at hsum
    have hcounts : (∑ r : Fin q, Rows.opportunityCount X q r) = X :=
      (Fin.sum_univ_eq_sum_range (fun r => Rows.opportunityCount X q r) q).trans (Rows.sum_opportunityCount X q hq)
    rw [hcounts] at hsum
    omega
  obtain ⟨cut, hc, _, hupper, r, hr⟩ := exists_first_rank_cut F rank hrank threshold
    (fun _ => Nat.succ_pos _) hattain
  have hcard : ∀ r : Fin q, ((F r).filter (fun n => rank n < cut)).card =
      ((classPoints X q r).filter (· ∈ rankPrefix T rank cut)).card := by
    intro r
    congr 1
    ext n
    constructor
    · intro hn
      obtain ⟨hnF, hncut⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnC, hnT⟩ := Finset.mem_filter.mp hnF
      exact Finset.mem_filter.mpr ⟨hnC, hnT, hncut⟩
    · intro hn
      obtain ⟨hnC, hnT, hncut⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hnC, hnT⟩, hncut⟩
  refine ⟨cut, hc, fun r => ?_, r, ?_⟩
  · rw [← hcard]
    exact hupper r
  · rw [← hcard]
    exact hr

theorem opportunityCount_doubling_compare {X Y q r s : ℕ} (hq : 0 < q)
    (hr : r < q) (hs : s < q) (hY : Y ≤ 2 * X + 1) :
    Rows.opportunityCount Y q s ≤ 2 * Rows.opportunityCount X q r + 4 := by
  have hp := (abs_le.mp (Rows.opportunityCount_close X q r hq hr)).1
  have hc := (abs_le.mp (Rows.opportunityCount_close Y q s hq hs)).2
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hq
  have hYReal : (Y : ℝ) ≤ 2 * X + 1 := by exact_mod_cast hY
  have hh : (Rows.opportunityCount Y q s : ℝ) ≤ 2 * Rows.opportunityCount X q r + 4 := by
    by_contra hnot
    have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hnot) hqReal
    nlinarith only [hp, hc, hqOne, hYReal, hlt]
  exact_mod_cast hh

theorem card_le_tail_add (Y : Finset ℕ) (B : ℕ) :
    Y.card ≤ (Y.filter (fun y => B < y)).card + B + 1 := by
  have hs : Y.filter (fun y => ¬ B < y) ⊆ Finset.range (B + 1) := by
    intro y hy
    have hh := (Finset.mem_filter.mp hy).2
    exact Finset.mem_range.mpr (by omega)
  have hh := Finset.card_le_card hs
  rw [Finset.card_range] at hh
  have he := Finset.card_filter_add_card_filter_not (s := Y) (fun y => B < y)
  omega

theorem old_residue_anchors {T : Set ℕ} {rank : ℕ → ℕ} (h : Admissible T rank) (q : ℕ) :
    ∃ (B : ℕ) (anchor : Fin q → ℕ), ∀ r : Fin q,
      (∃ a ∈ T, a % q = r.val) →
      anchor r ∈ T ∧ anchor r % q = r.val ∧ anchor r ≤ B ∧
        ∀ y, B < y → y ∈ T → rank (anchor r) < rank y := by
  have hex : ∀ r : Fin q, ∃ a : ℕ,
      (∃ b ∈ T, b % q = r.val) → a ∈ T ∧ a % q = r.val := by
    intro r
    by_cases hr : ∃ a ∈ T, a % q = r.val
    · obtain ⟨a, ha, hamod⟩ := hr
      exact ⟨a, fun _ => ⟨ha, hamod⟩⟩
    · exact ⟨0, fun hh => False.elim (hr hh)⟩
  choose anchor ha using hex
  let R := Finset.univ.sup (fun r => rank (anchor r))
  let A := Finset.univ.sup anchor
  obtain ⟨D, hD⟩ := (h.rankPrefix_finite (R + 1)).bddAbove
  refine ⟨max A D, anchor, ?_⟩
  intro r hr
  have harank : rank (anchor r) ≤ R := Finset.le_sup (f := fun s => rank (anchor s)) (Finset.mem_univ r)
  have haval : anchor r ≤ A := Finset.le_sup (f := anchor) (Finset.mem_univ r)
  refine ⟨(ha r hr).1, (ha r hr).2, haval.trans (le_max_left _ _), ?_⟩
  intro y hy hyT
  by_contra hbefore
  have hyrank : rank y < R + 1 := by omega
  have hyD := hD (show y ∈ rankPrefix T rank (R + 1) from ⟨hyT, hyrank⟩)
  omega

theorem reflection_child_lower {T : Set ℕ} {rank : ℕ → ℕ} (h : Admissible T rank)
    {X Y q B a cut₀ cut₁ : ℕ} (hq : 0 < q) (hXY : 2 * X ≤ Y) (hY : Y ≤ 2 * X + 1)
    (hcuts : cut₀ ≤ cut₁) (r j : Fin q) (t : Fin (2 * q))
    (ha : a ∈ T) (haB : a ≤ B)
    (hbefore : ∀ y, B < y → y ∈ T → rank a < rank y)
    (hsource : ((classPoints X q r).filter (· ∈ rankPrefix T rank cut₀)).card =
      Rows.opportunityCount X q r / 2 + 1)
    (hmod : ∀ y, B < y → y % q = r.val → (2 * y - a) % (2 * q) = t.val) :
    (Rows.opportunityCount Y q j : ℝ) / 4 - B - 2 ≤
      (((classPoints Y (2 * q) t).filter (· ∈ rankPrefix T rank cut₁)).card : ℝ) +
        ((classPoints Y (2 * q) t).filter (· ∉ T)).card := by
  let P := (classPoints X q r).filter (· ∈ rankPrefix T rank cut₀)
  let U := P.filter (fun y => B < y)
  have hU : ∀ y ∈ U, y ∈ rankPrefix T rank cut₁ := by
    intro y hy
    have hyP := (Finset.mem_filter.mp hy).1
    have hyPrefix := (Finset.mem_filter.mp hyP).2
    exact ⟨hyPrefix.1, lt_of_lt_of_le hyPrefix.2 hcuts⟩
  have hB : ∀ y ∈ U, a < y ∧ rank a < rank y := by
    intro y hy
    have hyB := (Finset.mem_filter.mp hy).2
    exact ⟨haB.trans_lt hyB, hbefore y hyB (hU y hy).1⟩
  have himage : ∀ y ∈ U, 2 * y - a ∈ classPoints Y (2 * q) t := by
    intro y hy
    obtain ⟨hyP, hyB⟩ := Finset.mem_filter.mp hy
    have hyC := (Finset.mem_filter.mp hyP).1
    obtain ⟨hyRange, hyr⟩ := Finset.mem_filter.mp hyC
    have hyX := Finset.mem_range.mp hyRange
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmod y hyB hyr⟩
  have href := h.reflection_card_le ha U (classPoints Y (2 * q) t) hU hB himage
  have htail := card_le_tail_add P B
  have hsize := opportunityCount_doubling_compare hq r.isLt j.isLt hY
  have hround : Rows.opportunityCount X q r ≤ 2 * P.card := by
    change Rows.opportunityCount X q r ≤ 2 *
      ((classPoints X q r).filter (· ∈ rankPrefix T rank cut₀)).card
    rw [hsource]
    have hh := Nat.div_add_mod (Rows.opportunityCount X q r) 2
    have hm := Nat.mod_lt (Rows.opportunityCount X q r) (by decide : 0 < 2)
    omega
  have htailReal : (P.card : ℝ) ≤ U.card + B + 1 := by exact_mod_cast htail
  have hsizeReal : (Rows.opportunityCount Y q j : ℝ) ≤ 2 * Rows.opportunityCount X q r + 4 := by
    exact_mod_cast hsize
  have hroundReal : (Rows.opportunityCount X q r : ℝ) ≤ 2 * P.card := by exact_mod_cast hround
  have hlower : (Rows.opportunityCount Y q j : ℝ) / 4 - B - 2 ≤ U.card := by
    nlinarith only [htailReal, hsizeReal, hroundReal]
  exact hlower.trans (by exact_mod_cast href)

def visitedFraction {n : ℕ} (w : Rows.Row n) (q r : ℕ) : ℝ :=
  (Rows.residueOptionCount w q r (some true) : ℝ) / Rows.opportunityCount n q r

def holeClassFraction {n : ℕ} (w : Rows.Row n) (q r : ℕ) : ℝ :=
  (Rows.residueOptionCount w q r none : ℝ) / Rows.opportunityCount n q r

theorem expected_fraction_eq {n : ℕ} (w : Rows.Row n) (q r : ℕ) :
    Rows.expectedResidueFraction w q r = visitedFraction w q r + holeClassFraction w q r / 2 := by
  unfold Rows.expectedResidueFraction Rows.expectedOneCount visitedFraction holeClassFraction
  ring

theorem fractions_nonneg {n : ℕ} (w : Rows.Row n) (q r : ℕ) :
    0 ≤ visitedFraction w q r ∧ 0 ≤ holeClassFraction w q r := by
  unfold visitedFraction holeClassFraction
  constructor <;> positivity

theorem fractions_add_le_one {n : ℕ} (w : Rows.Row n) (q r : ℕ) :
    visitedFraction w q r + holeClassFraction w q r ≤ 1 := by
  have hh := Rows.residueOptionCount_partition w q r
  have hsum : (Rows.residueOptionCount w q r (some true) : ℝ) +
      Rows.residueOptionCount w q r none ≤ Rows.opportunityCount n q r := by
    have hhReal : (Rows.residueOptionCount w q r (some true) : ℝ) +
        Rows.residueOptionCount w q r (some false) + Rows.residueOptionCount w q r none =
          Rows.opportunityCount n q r := by exact_mod_cast hh
    have : (0 : ℝ) ≤ Rows.residueOptionCount w q r (some false) := by positivity
    linarith
  unfold visitedFraction holeClassFraction
  rw [← add_div]
  exact div_le_one_of_le₀ hsum (Nat.cast_nonneg _)

theorem holeClassFraction_unit {n : ℕ} (w : Rows.Row n) (q r : ℕ) :
    holeClassFraction w q r ∈ Set.Icc (0 : ℝ) 1 := by
  have hh := fractions_add_le_one w q r
  have hn := fractions_nonneg w q r
  exact ⟨hn.2, by linarith⟩

theorem holeClassFraction_mul_opportunity {n : ℕ} (w : Rows.Row n) (q r : ℕ) :
    (Rows.opportunityCount n q r : ℝ) * holeClassFraction w q r = Rows.residueOptionCount w q r none := by
  by_cases hn : Rows.opportunityCount n q r = 0
  · have hpartition := Rows.residueOptionCount_partition w q r
    have hzero : Rows.residueOptionCount w q r none = 0 := by omega
    simp [hn, hzero, holeClassFraction]
  · unfold holeClassFraction
    exact mul_div_cancel₀ _ (by exact_mod_cast hn)

theorem optionCount_children {n : ℕ} (w : Rows.Row n) (q r : ℕ) (mark : Option Bool)
    (hq : 0 < q) (hr : r < q) :
    Rows.residueOptionCount w q r mark = Rows.residueOptionCount w (2 * q) r mark +
      Rows.residueOptionCount w (2 * q) (r + q) mark := by
  unfold Rows.residueOptionCount
  have heq : Finset.univ.filter (fun i : Fin n => i.val % q = r ∧ w i = mark) =
      Finset.univ.filter (fun i : Fin n => i.val % (2 * q) = r ∧ w i = mark) ∪
      Finset.univ.filter (fun i : Fin n => i.val % (2 * q) = r + q ∧ w i = mark) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [mod_doubling_iff i.val q r hq hr]
    tauto
  rw [heq]
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro i hi hi'
  have h₀ := (Finset.mem_filter.mp hi).2.1
  have h₁ := (Finset.mem_filter.mp hi').2.1
  omega

theorem opportunityCount_children (n q r : ℕ) (hq : 0 < q) (hr : r < q) :
    Rows.opportunityCount n q r = Rows.opportunityCount n (2 * q) r +
      Rows.opportunityCount n (2 * q) (r + q) := by
  have hh := Rows.residueMarkCount_children (fun _ : Fin n => true) q r true hq hr
  simpa only [Rows.residueMarkCount, Rows.opportunityCount, and_true] using hh

theorem emptyClass_holes (T : Set ℕ) (rank : ℕ → ℕ) (cut X q r : ℕ) (hempty : emptyClass T q r) :
    Rows.residueOptionCount (Rows.ofRank T rank cut 0 1 X) q r none = Rows.opportunityCount X q r := by
  unfold Rows.residueOptionCount Rows.opportunityCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun hh => hh.1
  · intro hir
    refine ⟨hir, ?_⟩
    have hiT : i.val ∉ T := fun hi => hempty ⟨i.val, hi, hir⟩
    simp [Rows.ofRank, hiT]

theorem eventually_holeClassFraction_ge {S : Set ℕ} (hS : Permutable S)
    (halpha : alpha ≤ 39 / 41) (rank : ℕ → ℕ) (q : ℕ) (hq : 0 < q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ cut : ℕ, ∀ r : Fin q,
      MirrorEnvelope.hStar - ε ≤ holeClassFraction (Rows.ofRank S rank cut 1 1 X) q r := by
  have hh : ∀ᶠ X in atTop, ∀ s : Fin q, (2 / 41 : ℝ) - ε ≤
      (intervalResidueCount Sᶜ 1 X q s : ℝ) / (intervalResidueCount Positives 1 X q s : ℝ) :=
    eventually_all.mpr (fun s => hS.eventually_residue_holeFraction_ge_two_div_fortyOne halpha hq s.isLt hε)
  filter_upwards [hh] with X hX
  intro cut r
  let s : Fin q := ⟨(1 + r.val) % q, Nat.mod_lt _ hq⟩
  have hnone := Rows.residueOptionCount_ofRank_none S rank cut 1 X q r (by decide) r.isLt
  have hopp := Rows.opportunityCount_interval 1 X q r (by decide) r.isLt
  have hend : 1 + X - 1 = X := by omega
  rw [hend] at hnone hopp
  have hmod : (1 + r.val) % q = s.val % q := by dsimp [s]; rw [Nat.mod_mod]
  rw [intervalResidueCount_congr_mod Sᶜ 1 X q hmod] at hnone
  rw [intervalResidueCount_congr_mod Positives 1 X q hmod] at hopp
  unfold holeClassFraction
  rw [hnone, hopp]
  exact hX s

private theorem hole_child_weight_lower {X : ℕ} (w : Rows.Row X) (q r : ℕ)
    (E : Prop) [Decidable E] (ε : ℝ) (hε : 0 ≤ ε)
    (hfrac : MirrorEnvelope.hStar - ε ≤ holeClassFraction w q r)
    (hE : E → Rows.residueOptionCount w q r none = Rows.opportunityCount X q r) :
    (MirrorEnvelope.hStar - ε) * Rows.opportunityCount X q r +
      (1 - MirrorEnvelope.hStar) * (if E then (1 : ℝ) else 0) * Rows.opportunityCount X q r ≤
        Rows.residueOptionCount w q r none := by
  by_cases he : E
  · rw [if_pos he, hE he]
    have hh := mul_nonneg hε (Nat.cast_nonneg (Rows.opportunityCount X q r) : (0 : ℝ) ≤ _)
    nlinarith only [hh]
  · simp only [he, ite_false, mul_zero, zero_mul, add_zero]
    have hh := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg (Rows.opportunityCount X q r) : (0 : ℝ) ≤ _)
    rw [holeClassFraction_mul_opportunity] at hh
    nlinarith only [hh]

private theorem balanced_holes_lower {N N₀ N₁ H H₀ H₁ z₀ z₁ ε : ℝ}
    (hN : N = N₀ + N₁) (hH : H = H₀ + H₁) (hbalance : N₁ ≤ N₀ ∧ N₀ ≤ N₁ + 1)
    (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1) (hz₁ : z₁ ∈ Set.Icc (0 : ℝ) 1)
    (hH₀ : (MirrorEnvelope.hStar - ε) * N₀ + (1 - MirrorEnvelope.hStar) * z₀ * N₀ ≤ H₀)
    (hH₁ : (MirrorEnvelope.hStar - ε) * N₁ + (1 - MirrorEnvelope.hStar) * z₁ * N₁ ≤ H₁) :
    (MirrorEnvelope.hStar + (1 - MirrorEnvelope.hStar) * (z₀ + z₁) / 2 - ε) * N - 1 ≤ H := by
  have hmin₀ : (N - 1) / 2 ≤ N₀ := by linarith
  have hmin₁ : (N - 1) / 2 ≤ N₁ := by linarith
  have hw₀ := mul_le_mul_of_nonneg_left hmin₀ hz₀.1
  have hw₁ := mul_le_mul_of_nonneg_left hmin₁ hz₁.1
  have hw : (z₀ + z₁) * N / 2 - 1 ≤ z₀ * N₀ + z₁ * N₁ := by
    nlinarith only [hw₀, hw₁, hz₀.2, hz₁.2]
  have hwcoeff := mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 1 - MirrorEnvelope.hStar by norm_num [MirrorEnvelope.hStar])
  have hsum : (MirrorEnvelope.hStar - ε) * N +
      (1 - MirrorEnvelope.hStar) * (z₀ * N₀ + z₁ * N₁) ≤ H := by
    rw [hN, hH]
    nlinarith only [hH₀, hH₁]
  have hstar : 0 ≤ MirrorEnvelope.hStar := by norm_num [MirrorEnvelope.hStar]
  nlinarith only [hwcoeff, hsum, hstar]

theorem empty_children_hole_lower (T : Set ℕ) (rank : ℕ → ℕ) (cut X q : ℕ)
    (hq : 0 < q) (r : Fin q) (hn : 0 < Rows.opportunityCount X q r)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hchildren : ∀ s : Fin (2 * q), MirrorEnvelope.hStar - ε ≤
      holeClassFraction (Rows.ofRank T rank cut 0 1 X) (2 * q) s) :
    MirrorEnvelope.hStar + (1 - MirrorEnvelope.hStar) * (emptyChildren T q r : ℝ) / 2 - ε -
      1 / Rows.opportunityCount X q r ≤ holeClassFraction (Rows.ofRank T rank cut 0 1 X) q r := by
  let w := Rows.ofRank T rank cut 0 1 X
  let z₀ : ℝ := if emptyClass T (2 * q) r then 1 else 0
  let z₁ : ℝ := if emptyClass T (2 * q) (r + q) then 1 else 0
  have hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1 := by dsimp [z₀]; split_ifs <;> norm_num
  have hz₁ : z₁ ∈ Set.Icc (0 : ℝ) 1 := by dsimp [z₁]; split_ifs <;> norm_num
  have hr0 : r.val < 2 * q := by omega
  have hr1 : r.val + q < 2 * q := by omega
  have hb₀ := hole_child_weight_lower w (2 * q) r (emptyClass T (2 * q) r) ε hε
    (hchildren ⟨r.val, hr0⟩) (emptyClass_holes T rank cut X (2 * q) r)
  have hb₁ := hole_child_weight_lower w (2 * q) (r + q) (emptyClass T (2 * q) (r + q)) ε hε
    (hchildren ⟨r.val + q, hr1⟩) (emptyClass_holes T rank cut X (2 * q) (r + q))
  have hN : (Rows.opportunityCount X q r : ℝ) = Rows.opportunityCount X (2 * q) r +
      Rows.opportunityCount X (2 * q) (r + q) := by exact_mod_cast opportunityCount_children X q r hq r.isLt
  have hH : (Rows.residueOptionCount w q r none : ℝ) = Rows.residueOptionCount w (2 * q) r none +
      Rows.residueOptionCount w (2 * q) (r + q) none := by exact_mod_cast optionCount_children w q r none hq r.isLt
  have hbalance := Rows.opportunityCount_children_balanced X q r hq r.isLt
  have hbalanceReal : (Rows.opportunityCount X (2 * q) (r + q) : ℝ) ≤ Rows.opportunityCount X (2 * q) r ∧
      (Rows.opportunityCount X (2 * q) r : ℝ) ≤ Rows.opportunityCount X (2 * q) (r + q) + 1 := by
    exact_mod_cast hbalance
  have hraw := balanced_holes_lower hN hH hbalanceReal hz₀ hz₁ hb₀ hb₁
  have he : z₀ + z₁ = (emptyChildren T q r : ℝ) := by
    simp only [z₀, z₁, emptyChildren, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [he] at hraw
  have hnReal : (0 : ℝ) < Rows.opportunityCount X q r := by exact_mod_cast hn
  unfold holeClassFraction
  apply (le_div_iff₀ hnReal).mpr
  have hcancel : (MirrorEnvelope.hStar + (1 - MirrorEnvelope.hStar) * (emptyChildren T q r : ℝ) / 2 - ε -
      1 / Rows.opportunityCount X q r) * (Rows.opportunityCount X q r : ℝ) =
      (MirrorEnvelope.hStar + (1 - MirrorEnvelope.hStar) * (emptyChildren T q r : ℝ) / 2 - ε) *
        Rows.opportunityCount X q r - 1 := by field_simp
  rw [hcancel]
  exact hraw

private theorem weighted_mean_term_error {n q a p : ℝ} (hn : 0 < n) (hq : 0 < q)
    (hclose : |q * a - n| ≤ q) (hp : 0 ≤ p) (hpone : p ≤ 1) :
    |p / q - a * p / n| ≤ 1 / n := by
  have heq : p / q - a * p / n = p * (n - q * a) / (q * n) := by field_simp
  have hclose' : |n - q * a| ≤ q := by simpa only [abs_sub_comm] using hclose
  rw [heq, abs_div, abs_of_pos (mul_pos hq hn), abs_mul, abs_of_nonneg hp]
  have hnum : p * |n - q * a| ≤ q := by
    calc
      _ ≤ 1 * q := mul_le_mul hpone hclose' (abs_nonneg _) (by norm_num)
      _ = q := one_mul _
  calc
    _ ≤ q / (q * n) := div_le_div_of_nonneg_right hnum (mul_nonneg hq.le hn.le)
    _ = 1 / n := by field_simp

theorem weighted_residue_mean_error {n q : ℕ} (hq : 0 < q) (hn : 0 < n)
    (f : Fin q → ℝ) (hf : ∀ r, f r ∈ Set.Icc (0 : ℝ) 1) :
    |(1 / (q : ℝ)) * (∑ r : Fin q, f r) - (1 / (n : ℝ)) *
      (∑ r : Fin q, (Rows.opportunityCount n q r : ℝ) * f r)| ≤ (q : ℝ) / n := by
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hq
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
  let D := fun r : Fin q => f r / q - (Rows.opportunityCount n q r : ℝ) * f r / n
  have hD : ∀ r : Fin q, |D r| ≤ 1 / n := fun r =>
    weighted_mean_term_error hnReal hqReal (Rows.opportunityCount_close n q r hq r.isLt) (hf r).1 (hf r).2
  have heq : (1 / (q : ℝ)) * (∑ r : Fin q, f r) - (1 / (n : ℝ)) *
      (∑ r : Fin q, (Rows.opportunityCount n q r : ℝ) * f r) = ∑ r : Fin q, D r := by
    simp only [D, Finset.sum_sub_distrib, ← Finset.sum_div, one_div_mul_eq_div]
  rw [heq]
  calc
    _ ≤ ∑ r : Fin q, |D r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin q, (1 : ℝ) / n := Finset.sum_le_sum (fun r _ => hD r)
    _ = (q : ℝ) / n := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem mean_holeClassFraction_le {n q : ℕ} (w : Rows.Row n) (hq : 0 < q) (hn : 0 < n) :
    (1 / (q : ℝ)) * (∑ r : Fin q, holeClassFraction w q r) ≤ Rows.holeFraction w + (q : ℝ) / n := by
  have hh := weighted_residue_mean_error hq hn (fun r => holeClassFraction w q r)
    (fun r => holeClassFraction_unit w q r)
  have hsum : (∑ r : Fin q, (Rows.opportunityCount n q r : ℝ) * holeClassFraction w q r) = Rows.holeCount w := by
    simp only [holeClassFraction_mul_opportunity]
    calc
      _ = ∑ r ∈ Finset.range q, (Rows.residueOptionCount w q r none : ℝ) :=
        Fin.sum_univ_eq_sum_range (fun r => (Rows.residueOptionCount w q r none : ℝ)) q
      _ = _ := by exact_mod_cast Rows.sum_residueOptionCount w q none hq
  rw [hsum] at hh
  have hu := (abs_le.mp hh).2
  unfold Rows.holeFraction
  simp only [one_div_mul_eq_div] at hu ⊢
  linarith only [hu]

theorem reflection_parent_lower {T : Set ℕ} {rank : ℕ → ℕ} (h : Admissible T rank)
    (q : ℕ) [NeZero q] {X Y B cut₀ cut₁ : ℕ}
    (hXY : 2 * X ≤ Y) (hY : Y ≤ 2 * X + 1) (hcuts : cut₀ ≤ cut₁)
    (anchor : Fin (2 * q) → ℕ)
    (hanchor : ∀ s : Fin (2 * q), (∃ a ∈ T, a % (2 * q) = s.val) →
      anchor s ∈ T ∧ anchor s % (2 * q) = s.val ∧ anchor s ≤ B ∧
        ∀ y, B < y → y ∈ T → rank (anchor s) < rank y)
    (r : Fin q)
    (hsource : ((classPoints X q r).filter (· ∈ rankPrefix T rank cut₀)).card =
      Rows.opportunityCount X q r / 2 + 1)
    (j : Fin q) (hn : 0 < Rows.opportunityCount Y q j) :
    1 / 2 - (emptyChildren T q (mirrorPerm q r j) : ℝ) / 4 -
      2 * ((B : ℝ) + 2) / Rows.opportunityCount Y q j ≤
        visitedFraction (Rows.ofRank T rank cut₁ 0 1 Y) q j +
          holeClassFraction (Rows.ofRank T rank cut₁ 0 1 Y) q j := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  letI : NeZero (2 * q) := ⟨by omega⟩
  let C : ZMod (2 * q) → ℝ := fun z => if emptyClass T (2 * q) z.val then 1 else 0
  let s := fun t : Fin (2 * q) => (⟨(2 * (r.val : ZMod (2 * q)) - t.val).val, ZMod.val_lt _⟩ : Fin (2 * q))
  let b := fun t : Fin (2 * q) => C (2 * (r.val : ZMod (2 * q)) - t.val)
  let V := fun t : Fin (2 * q) =>
    (((classPoints Y (2 * q) t).filter (· ∈ rankPrefix T rank cut₁)).card : ℝ)
  let H := fun t : Fin (2 * q) => (((classPoints Y (2 * q) t).filter (· ∉ T)).card : ℝ)
  let L : ℝ := (Rows.opportunityCount Y q j : ℝ) / 4 - B - 2
  have hsingle : ∀ t : Fin (2 * q), (1 - b t) * L ≤ V t + H t := by
    intro t
    by_cases he : emptyClass T (2 * q) (s t).val
    · have hb : b t = 1 := by dsimp [b, C]; exact if_pos he
      rw [hb, sub_self, zero_mul]
      dsimp [V, H]
      positivity
    · have hnonempty : ∃ a ∈ T, a % (2 * q) = (s t).val := not_not.mp he
      obtain ⟨haT, hamod, haB, habefore⟩ := hanchor (s t) hnonempty
      have hmod : ∀ y, B < y → y % q = r.val → (2 * y - anchor (s t)) % (2 * q) = t.val := by
        intro y hy hyr
        exact reflection_mod hq r t (by omega) hyr hamod
      have hlower := reflection_child_lower h hq hXY hY hcuts r j t haT haB habefore hsource hmod
      have hb : b t = 0 := by dsimp [b, C]; exact if_neg he
      simpa only [hb, sub_zero, one_mul] using hlower
  let t₀ : Fin (2 * q) := ⟨j.val, by omega⟩
  let t₁ : Fin (2 * q) := ⟨j.val + q, by omega⟩
  have hbad : b t₀ + b t₁ = (emptyChildren T q (mirrorPerm q r j) : ℝ) := by
    have hh := reflected_child_sum q r j C
    have hv₀ : (((mirrorPerm q r j).val : ℕ) : ZMod (2 * q)).val = (mirrorPerm q r j).val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := (mirrorPerm q r j).isLt; omega)]
    have hv₁ : ((((mirrorPerm q r j).val : ℕ) : ZMod (2 * q)) + q).val = (mirrorPerm q r j).val + q := by
      rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := (mirrorPerm q r j).isLt; omega)]
    dsimp only [b, t₀, t₁]
    rw [Nat.cast_add]
    simpa only [C, hv₀, hv₁, emptyChildren, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hh
  have hV : (((classPoints Y q j).filter (· ∈ rankPrefix T rank cut₁)).card : ℝ) = V t₀ + V t₁ := by
    dsimp only [V, t₀, t₁, classPoints]
    exact_mod_cast residue_filter_card_children_with (Finset.range Y)
      (fun n => n ∈ rankPrefix T rank cut₁) hq j.isLt
  have hH : (((classPoints Y q j).filter (· ∉ T)).card : ℝ) = H t₀ + H t₁ := by
    dsimp only [H, t₀, t₁, classPoints]
    exact_mod_cast residue_filter_card_children_with (Finset.range Y) (fun n => n ∉ T) hq j.isLt
  have hcombined : (2 - (emptyChildren T q (mirrorPerm q r j) : ℝ)) * L ≤
      (((classPoints Y q j).filter (· ∈ rankPrefix T rank cut₁)).card : ℝ) +
        ((classPoints Y q j).filter (· ∉ T)).card := by
    calc
      _ = (1 - b t₀) * L + (1 - b t₁) * L := by rw [← hbad]; ring
      _ ≤ (V t₀ + H t₀) + (V t₁ + H t₁) := add_le_add (hsingle t₀) (hsingle t₁)
      _ = _ := by rw [hV, hH]; ring
  rw [classPoints_optionCount T rank cut₁ Y q j, classPoints_holeCount T rank cut₁ Y q j] at hcombined
  have herror := mul_nonneg (Nat.cast_nonneg (emptyChildren T q (mirrorPerm q r j)) : (0 : ℝ) ≤ _)
    (show 0 ≤ (B : ℝ) + 2 by positivity)
  have hraw : (1 / 2 - (emptyChildren T q (mirrorPerm q r j) : ℝ) / 4) *
      Rows.opportunityCount Y q j - 2 * ((B : ℝ) + 2) ≤
      (Rows.residueOptionCount (Rows.ofRank T rank cut₁ 0 1 Y) q j (some true) : ℝ) +
        Rows.residueOptionCount (Rows.ofRank T rank cut₁ 0 1 Y) q j none := by
    dsimp [L] at hcombined
    nlinarith only [hcombined, herror]
  have hnReal : (0 : ℝ) < Rows.opportunityCount Y q j := by exact_mod_cast hn
  unfold visitedFraction holeClassFraction
  rw [← add_div]
  apply (le_div_iff₀ hnReal).mpr
  have hcancel : (1 / 2 - (emptyChildren T q (mirrorPerm q r j) : ℝ) / 4 -
      2 * ((B : ℝ) + 2) / Rows.opportunityCount Y q j) * (Rows.opportunityCount Y q j : ℝ) =
      (1 / 2 - (emptyChildren T q (mirrorPerm q r j) : ℝ) / 4) * Rows.opportunityCount Y q j -
        2 * ((B : ℝ) + 2) := by field_simp
  rw [hcancel]
  exact hraw

theorem pair_lower_of_mirror_constraints {n q : ℕ} (w : Rows.Row n)
    (hq : 0 < q) (hqn : q ≤ n) (τ : Fin q ≃ Fin q) (hτ : ∀ j, τ (τ j) = j)
    (e : Fin q → ℕ) (he : ∀ j, e j ≤ 2) (budget δ : ℝ) (hδ : 0 ≤ δ)
    (hhalf : ∀ r : Fin q, visitedFraction w q r ≤ 1 / 2 + δ)
    (hreflect : ∀ r : Fin q, 1 / 2 - (e r : ℝ) / 4 - δ ≤
      visitedFraction w q r + holeClassFraction w q r)
    (hlower : ∀ r : Fin q, MirrorEnvelope.hStar + (1 - MirrorEnvelope.hStar) *
      (e (τ r) : ℝ) / 2 - δ ≤ holeClassFraction w q r)
    (hbudget : (∑ r : Fin q, holeClassFraction w q r) ≤ (q : ℝ) * (budget + δ)) :
    (1 - MirrorEnvelope.hStar ^ 2 - MirrorEnvelope.κ * (budget - MirrorEnvelope.hStar)) / 2 -
      (3 + MirrorEnvelope.κ) * δ - 2 * q / n ≤ Rows.normalizedPairCount w q := by
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hq
  have henv := MirrorEnvelope.sum_mirror_envelope_with_error τ hτ e he
    (fun r : Fin q => holeClassFraction w q r) (fun r => holeClassFraction_unit w q r) δ hδ hlower
  simp only [Fintype.card_fin] at henv
  have hdefect : ∀ r : Fin q, (2 * Rows.expectedResidueFraction w q r - 1) ^ 2 ≤
      MirrorEnvelope.mirrorDefect (e r) (holeClassFraction w q r) + 4 * δ := by
    intro r
    have hh := MirrorEnvelope.cut_defect_le_with_error (e r) (fractions_nonneg w q r).1
      (hhalf r) (fractions_add_le_one w q r) (hreflect r) (holeClassFraction_unit w q r) hδ
    simpa only [← expected_fraction_eq, sq_abs] using hh
  have hsumDefect := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hdefect r)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsumDefect
  have hbudgetκ := mul_le_mul_of_nonneg_left hbudget
    (show 0 ≤ MirrorEnvelope.κ by norm_num [MirrorEnvelope.κ])
  have henergy : (∑ r : Fin q, (2 * Rows.expectedResidueFraction w q r - 1) ^ 2) ≤
      (q : ℝ) * (MirrorEnvelope.hStar ^ 2 + MirrorEnvelope.κ * (budget - MirrorEnvelope.hStar) +
        (6 + 2 * MirrorEnvelope.κ) * δ) := by
    nlinarith only [henv, hsumDefect, hbudgetκ]
  have hidentity : (∑ r : Fin q, 2 * Rows.expectedResidueFraction w q r *
      (1 - Rows.expectedResidueFraction w q r)) =
      ((q : ℝ) - ∑ r : Fin q, (2 * Rows.expectedResidueFraction w q r - 1) ^ 2) / 2 := by
    have hp : ∀ p : ℝ, 2 * p * (1 - p) = (1 - (2 * p - 1) ^ 2) / 2 := by intro p; ring
    simp_rw [hp]
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hmean : (1 - MirrorEnvelope.hStar ^ 2 - MirrorEnvelope.κ * (budget - MirrorEnvelope.hStar)) / 2 -
      (3 + MirrorEnvelope.κ) * δ ≤
      (∑ r : Fin q, 2 * Rows.expectedResidueFraction w q r * (1 - Rows.expectedResidueFraction w q r)) / q := by
    apply (le_div_iff₀ hqReal).mpr
    rw [hidentity]
    nlinarith only [henergy]
  have hE := Rows.normalizedPairCount_fraction_error w q hq hqn
  have hsum : (∑ r ∈ Finset.range q, 2 * Rows.expectedResidueFraction w q r *
      (1 - Rows.expectedResidueFraction w q r)) =
      ∑ r : Fin q, 2 * Rows.expectedResidueFraction w q r * (1 - Rows.expectedResidueFraction w q r) :=
    (Fin.sum_univ_eq_sum_range (fun r => 2 * Rows.expectedResidueFraction w q r *
      (1 - Rows.expectedResidueFraction w q r)) q).symm
  rw [hsum, one_div_mul_eq_div] at hE
  have hElo := (abs_le.mp hE).1
  linarith only [hmean, hElo]

theorem half_fraction_upper (T : Set ℕ) (rank : ℕ → ℕ) (cut Y q : ℕ) (j : Fin q)
    (hn : 0 < Rows.opportunityCount Y q j)
    (hcut : ((classPoints Y q j).filter (· ∈ rankPrefix T rank cut)).card ≤
      Rows.opportunityCount Y q j / 2 + 1) :
    visitedFraction (Rows.ofRank T rank cut 0 1 Y) q j ≤ 1 / 2 + 1 / Rows.opportunityCount Y q j := by
  rw [classPoints_optionCount T rank cut Y q j] at hcut
  have htwice : 2 * Rows.residueOptionCount (Rows.ofRank T rank cut 0 1 Y) q j (some true) ≤
      Rows.opportunityCount Y q j + 2 := by
    have hh := Nat.div_mul_le_self (Rows.opportunityCount Y q j) 2
    omega
  have htwiceReal : (2 : ℝ) * Rows.residueOptionCount (Rows.ofRank T rank cut 0 1 Y) q j (some true) ≤
      Rows.opportunityCount Y q j + 2 := by exact_mod_cast htwice
  have hnReal : (0 : ℝ) < Rows.opportunityCount Y q j := by exact_mod_cast hn
  unfold visitedFraction
  apply (div_le_iff₀ hnReal).mpr
  have heq : ((1 / 2 : ℝ) + 1 / Rows.opportunityCount Y q j) * Rows.opportunityCount Y q j =
      (Rows.opportunityCount Y q j : ℝ) / 2 + 1 := by field_simp
  rw [heq]
  linarith only [htwiceReal]

theorem pair_lower_from_two_cuts {T : Set ℕ} {rank : ℕ → ℕ} (h : Admissible T rank)
    (q : ℕ) [NeZero q] {X Y B cut₀ cut₁ : ℕ}
    (hXY : 2 * X ≤ Y) (hY : Y ≤ 2 * X + 1) (hcuts : cut₀ ≤ cut₁)
    (anchor : Fin (2 * q) → ℕ)
    (hanchor : ∀ s : Fin (2 * q), (∃ a ∈ T, a % (2 * q) = s.val) →
      anchor s ∈ T ∧ anchor s % (2 * q) = s.val ∧ anchor s ≤ B ∧
        ∀ y, B < y → y ∈ T → rank (anchor s) < rank y)
    (r : Fin q)
    (hsource : ((classPoints X q r).filter (· ∈ rankPrefix T rank cut₀)).card =
      Rows.opportunityCount X q r / 2 + 1)
    (hupper : ∀ j : Fin q, ((classPoints Y q j).filter (· ∈ rankPrefix T rank cut₁)).card ≤
      Rows.opportunityCount Y q j / 2 + 1)
    (hqn : q ≤ Y) (hn : ∀ j : Fin q, 0 < Rows.opportunityCount Y q j)
    (budget δ : ℝ) (hδ : 0 < δ)
    (hinverse : ∀ j : Fin q, 1 / (Rows.opportunityCount Y q j : ℝ) ≤ δ / 2)
    (hanchorError : ∀ j : Fin q, 2 * ((B : ℝ) + 2) / Rows.opportunityCount Y q j ≤ δ)
    (hchildren : ∀ s : Fin (2 * q), MirrorEnvelope.hStar - δ / 2 ≤
      holeClassFraction (Rows.ofRank T rank cut₁ 0 1 Y) (2 * q) s)
    (hholes : Rows.holeFraction (Rows.ofRank T rank cut₁ 0 1 Y) ≤ budget)
    (hrounding : (q : ℝ) / Y ≤ δ) :
    (1 - MirrorEnvelope.hStar ^ 2 - MirrorEnvelope.κ * (budget - MirrorEnvelope.hStar)) / 2 -
      (3 + MirrorEnvelope.κ) * δ - 2 * q / Y ≤ Rows.normalizedPairCount (Rows.ofRank T rank cut₁ 0 1 Y) q := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hq
  let τ := mirrorPerm q r
  let e := fun j : Fin q => emptyChildren T q (τ j)
  apply pair_lower_of_mirror_constraints _ hq hqn τ (mirrorPerm_involution q r) e
    (fun j => emptyChildren_le_two T q (τ j)) budget δ hδ.le
  · intro j
    have hh := half_fraction_upper T rank cut₁ Y q j (hn j) (hupper j)
    linarith only [hh, hinverse j, hδ]
  · intro j
    have hh := reflection_parent_lower h q hXY hY hcuts anchor hanchor r hsource j (hn j)
    change 1 / 2 - (emptyChildren T q (mirrorPerm q r j) : ℝ) / 4 - δ ≤ _
    linarith only [hh, hanchorError j]
  · intro j
    have hh := empty_children_hole_lower T rank cut₁ Y q hq j (hn j) (δ / 2) (by positivity) hchildren
    change MirrorEnvelope.hStar + (1 - MirrorEnvelope.hStar) *
      (emptyChildren T q (mirrorPerm q r (mirrorPerm q r j)) : ℝ) / 2 - δ ≤ _
    rw [mirrorPerm_involution q r j]
    linarith only [hh, hinverse j]
  · have hh := mean_holeClassFraction_le (Rows.ofRank T rank cut₁ 0 1 Y) hq (hq.trans_le hqn)
    have hmean : (∑ j : Fin q, holeClassFraction (Rows.ofRank T rank cut₁ 0 1 Y) q j) / q ≤ budget + δ := by
      rw [one_div_mul_eq_div] at hh
      linarith only [hh, hholes, hrounding]
    simpa only [mul_comm] using (div_le_iff₀ hqReal).mp hmean

theorem exists_doubling_cut (halpha : alpha ≤ 39 / 41) {S : Set ℕ} (hS : Permutable S)
    {c : ℝ} (hc : 0 < c)
    (hbudget : ∀ᶠ k in atTop, (missingCount S 1 (doublingScale c k) : ℝ) ≤ (doublingScale c k : ℝ) / 18)
    (q : ℕ) (hq : 0 < q) (ε : ℝ) (hε : 0 < ε) (M₀ : ℕ) :
    ∃ M : ℕ, M₀ ≤ M ∧ ∃ w : Rows.Row M, Rows.RealizableRow M (Rows.extend w) ∧
      Rows.holeFraction w ≤ (1 / 18 : ℝ) + ε ∧
        (13297159 / 26869104 : ℝ) - ε ≤ Rows.normalizedPairCount w q := by
  letI : NeZero q := ⟨hq.ne'⟩
  have hPerm := hS
  obtain ⟨hpos, rank, h⟩ := hS
  let T := shiftedSet S
  let ρ := shiftedRank rank
  have hT : Admissible T ρ := admissible_shifted h
  obtain ⟨B, anchor, hanchor⟩ := old_residue_anchors hT (2 * q)
  have hgood := ((doublingScale_tendsto hc).eventually_gt_atTop 0).and hbudget
  obtain ⟨K, hK⟩ := eventually_atTop.mp hgood
  let N := fun k => doublingScale c (K + k)
  have hNpos : ∀ k, 0 < N k := fun k => (hK (K + k) (by omega)).1
  have hNholes : ∀ k, (missingCount S 1 (N k) : ℝ) ≤ (N k : ℝ) / 18 :=
    fun k => (hK (K + k) (by omega)).2
  have hN : Tendsto N atTop atTop := (doublingScale_tendsto hc).comp
    (tendsto_atTop_mono (fun k : ℕ => by omega : ∀ k : ℕ, k ≤ K + k) tendsto_id)
  have hcut : ∀ k, ∃ cut : ℕ, 0 < cut ∧
      (∀ r : Fin q, ((classPoints (N k) q r).filter (· ∈ rankPrefix T ρ cut)).card ≤
        Rows.opportunityCount (N k) q r / 2 + 1) ∧
      ∃ r : Fin q, ((classPoints (N k) q r).filter (· ∈ rankPrefix T ρ cut)).card =
        Rows.opportunityCount (N k) q r / 2 + 1 := by
    intro k
    apply exists_half_cut hT (N k) q hq
    have hh : (((Finset.range (N k)).filter (· ∈ T)).card : ℝ) + missingCount S 1 (N k) = N k := by
      exact_mod_cast shifted_occupied_add_holes S (N k)
    have hnReal : (0 : ℝ) < N k := by exact_mod_cast hNpos k
    have hocc : (N k : ℝ) < 2 * (((Finset.range (N k)).filter (· ∈ T)).card : ℝ) := by
      nlinarith only [hh, hnReal, hNholes k]
    exact_mod_cast hocc
  choose cut hcutpos hupper r hsource using hcut
  let δ := ε / (4 + MirrorEnvelope.κ)
  have hκ : 0 < 4 + MirrorEnvelope.κ := by norm_num [MirrorEnvelope.κ]
  have hδ : 0 < δ := div_pos hε hκ
  have hδeq : (4 + MirrorEnvelope.κ) * δ = ε := by dsimp [δ]; field_simp
  let Y := fun k => N (k + 1)
  have hY : Tendsto Y atTop atTop := hN.comp (tendsto_add_atTop_nat 1)
  have hYReal : Tendsto (fun k => (Y k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hY
  have hsize : ∀ᶠ k in atTop, q ≤ Y k ∧ M₀ ≤ Y k :=
    (hY.eventually_ge_atTop q).and (hY.eventually_ge_atTop M₀)
  have hop : ∀ᶠ k in atTop, ∀ j : Fin q, 0 < Rows.opportunityCount (Y k) q j := by
    exact eventually_all.mpr (fun j => (opportunityCount_tendsto hY q hq (fun _ => j)).eventually_gt_atTop 0)
  have hinverse : ∀ᶠ k in atTop, ∀ j : Fin q,
      1 / (Rows.opportunityCount (Y k) q j : ℝ) ≤ δ / 2 := by
    apply eventually_all.mpr
    intro j
    have hh := (tendsto_natCast_atTop_atTop.comp (opportunityCount_tendsto hY q hq (fun _ => j))).const_div_atTop (1 : ℝ)
    exact (hh.eventually (Iio_mem_nhds (show (0 : ℝ) < δ / 2 by positivity))).mono (fun _ hi => hi.le)
  have hanchorError : ∀ᶠ k in atTop, ∀ j : Fin q,
      2 * ((B : ℝ) + 2) / Rows.opportunityCount (Y k) q j ≤ δ := by
    apply eventually_all.mpr
    intro j
    have hh := (tendsto_natCast_atTop_atTop.comp (opportunityCount_tendsto hY q hq (fun _ => j))).const_div_atTop
      (2 * ((B : ℝ) + 2))
    exact (hh.eventually (Iio_mem_nhds hδ)).mono (fun _ hi => hi.le)
  have hrounding : ∀ᶠ k in atTop, (2 * q : ℝ) / Y k ≤ δ :=
    ((hYReal.const_div_atTop (2 * q : ℝ)).eventually (Iio_mem_nhds hδ)).mono (fun _ hi => hi.le)
  have hchildren : ∀ᶠ k in atTop, ∀ s : Fin (2 * q), MirrorEnvelope.hStar - δ / 2 ≤
      holeClassFraction (Rows.ofRank T ρ (cut (k + 1)) 0 1 (Y k)) (2 * q) s := by
    have hh := eventually_holeClassFraction_ge hPerm halpha rank (2 * q) (by omega)
      (show 0 < δ / 2 by positivity)
    filter_upwards [hY.eventually hh] with k hk
    intro s
    change MirrorEnvelope.hStar - δ / 2 ≤ holeClassFraction
      (Rows.ofRank (shiftedSet S) (shiftedRank rank) (cut (k + 1)) 0 1 (Y k)) (2 * q) s
    rw [shifted_row]
    exact hk (cut (k + 1)) s
  obtain ⟨k, hstep, ⟨hqY, hM⟩, hopk, hinvk, hAk, hroundk, hchildk⟩ :=
    ((frequently_nondecreasing_step cut).and_eventually
      (hsize.and (hop.and (hinverse.and (hanchorError.and (hrounding.and hchildren)))))).exists
  let w := Rows.ofRank T ρ (cut (k + 1)) 0 1 (Y k)
  have hholes : Rows.holeFraction w ≤ (1 / 18 : ℝ) := by
    unfold Rows.holeFraction
    change (Rows.holeCount (Rows.ofRank (shiftedSet S) (shiftedRank rank) (cut (k + 1)) 0 1 (Y k)) : ℝ) / Y k ≤ _
    rw [shifted_holeCount]
    apply (div_le_iff₀ (by exact_mod_cast hNpos (k + 1) : (0 : ℝ) < Y k)).mpr
    nlinarith only [hNholes (k + 1)]
  have hgeometry : 2 * N k ≤ Y k ∧ Y k ≤ 2 * N k + 1 := by
    simpa only [Y, N, Nat.add_assoc] using doublingScale_step hc.le (K + k)
  have hqround : (q : ℝ) / Y k ≤ δ := by
    have hh : (q : ℝ) / Y k ≤ (2 * q : ℝ) / Y k :=
      div_le_div_of_nonneg_right (by have hh : (0 : ℝ) ≤ q := Nat.cast_nonneg q; linarith) (Nat.cast_nonneg _)
    exact hh.trans hroundk
  have hpair := pair_lower_from_two_cuts hT q hgeometry.1 hgeometry.2 hstep anchor hanchor (r k) (hsource k)
    (hupper (k + 1)) hqY hopk (1 / 18) δ hδ hinvk hAk hchildk hholes hqround
  rw [MirrorEnvelope.beta_pair_lower_value] at hpair
  refine ⟨Y k, hM, w, ?_, by linarith only [hholes, hε], ?_⟩
  · change Rows.RealizableRow (Y k) (Rows.extend
      (Rows.ofRank (shiftedSet S) (shiftedRank rank) (cut (k + 1)) 0 1 (Y k)))
    rw [shifted_row]
    exact Rows.realizableRow_ofRank h (cut (k + 1)) 1 (Y k)
  · change (13297159 / 26869104 : ℝ) - ε ≤ Rows.normalizedPairCount
      (Rows.ofRank T ρ (cut (k + 1)) 0 1 (Y k)) q
    linarith only [hpair, hroundk, hδeq]

end BetaCuts

theorem doublingDensityStatement_of_joint_bound (halpha : alpha ≤ 39 / 41)
    (hjoint : JointDifferenceBound (1 / 18) (493890 / 1000000)) : DoublingDensityStatement := by
  intro S hS c hc
  by_contra hbad
  have hbudget : ∀ᶠ k in atTop,
      (missingCount S 1 (doublingScale c k) : ℝ) ≤ (doublingScale c k : ℝ) / 18 := by
    simpa only [not_frequently, not_lt] using hbad
  have hseq : ∀ K : ℕ, Nonempty (RowCutSequence (1 / 18) (13297159 / 26869104) (2 ^ (K + 1) * 960)) := by
    intro K
    apply RowCutSequence.nonempty_of_arbitrarily_large (by positivity)
    exact BetaCuts.exists_doubling_cut halpha hS hc hbudget (2 ^ (K + 1) * 960) (by positivity)
  have hh := hjoint (13297159 / 26869104) hseq
  norm_num at hh

end
end Erdos197Density

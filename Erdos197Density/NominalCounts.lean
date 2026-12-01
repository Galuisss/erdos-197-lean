import Erdos197Density.StageCounting
import Erdos197Density.GridVariation
import Erdos197Density.GridSeparation

namespace Erdos197Density
namespace NominalCounts

open Classical

def integerResidueInterval (d : ℕ) (a : ℤ) (u v : ℚ) : Finset ℤ :=
  (Finset.Ico ⌈u⌉ ⌈v⌉).filter (fun n => n % (d : ℤ) = a % (d : ℤ))

theorem mem_integerResidueInterval {d : ℕ} {a n : ℤ} {u v : ℚ} :
    n ∈ integerResidueInterval d a u v ↔ u ≤ (n : ℚ) ∧ (n : ℚ) < v ∧
      n % (d : ℤ) = a % (d : ℤ) := by
  simp only [integerResidueInterval, Finset.mem_filter, Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]
  tauto

theorem integerResidueInterval_eq_image (d : ℕ) (hd : 0 < d) (a : ℤ) (u v : ℚ) :
    integerResidueInterval d a u v =
      (Finset.Ico ⌈(u - a) / d⌉ ⌈(v - a) / d⌉).image (fun z : ℤ => a + d * z) := by
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  ext n
  constructor
  · intro hn
    obtain ⟨hnu, hnv, hmod⟩ := mem_integerResidueInterval.mp hn
    let z := n / (d : ℤ) - a / (d : ℤ)
    have hnrep := Int.emod_add_ediv_mul n (d : ℤ)
    have harep := Int.emod_add_ediv_mul a (d : ℤ)
    have heq : a + (d : ℤ) * z = n := by dsimp [z]; nlinarith
    have heqQ : (a : ℚ) + (d : ℚ) * (z : ℚ) = n := by exact_mod_cast heq
    apply Finset.mem_image.mpr
    refine ⟨z, Finset.mem_Ico.mpr ⟨?_, ?_⟩, heq⟩
    · apply Int.ceil_le.mpr
      apply (div_le_iff₀ hdQ).mpr
      nlinarith
    · apply Int.lt_ceil.mpr
      apply (lt_div_iff₀ hdQ).mpr
      nlinarith
  · intro hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
    have hzb := Finset.mem_Ico.mp hz
    have hlo := (div_le_iff₀ hdQ).mp (Int.ceil_le.mp hzb.1)
    have hhi := (lt_div_iff₀ hdQ).mp (Int.lt_ceil.mp hzb.2)
    apply mem_integerResidueInterval.mpr
    refine ⟨?_, ?_, ?_⟩
    · push_cast
      nlinarith
    · push_cast
      nlinarith
    · simp

theorem integerResidueInterval_card (d : ℕ) (hd : 0 < d) (a : ℤ) (u v : ℚ) :
    (integerResidueInterval d a u v).card = (⌈(v - a) / d⌉ - ⌈(u - a) / d⌉).toNat := by
  rw [integerResidueInterval_eq_image d hd, Finset.card_image_of_injective, Int.card_Ico]
  intro x y hxy
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  nlinarith

/-- Every half-open interval has a uniform residue-class rounding error below one. -/
theorem integerResidueInterval_error (d : ℕ) (hd : 0 < d) (a : ℤ) {u v : ℚ} (huv : u ≤ v) :
    |((integerResidueInterval d a u v).card : ℚ) - (v - u) / d| < 1 := by
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  have hmono : ⌈(u - a) / d⌉ ≤ ⌈(v - a) / d⌉ :=
    Int.ceil_mono (div_le_div_of_nonneg_right (by linarith) hdQ.le)
  have hcount : ((integerResidueInterval d a u v).card : ℚ) =
      (⌈(v - a) / d⌉ : ℚ) - ⌈(u - a) / d⌉ := by
    rw [integerResidueInterval_card d hd]
    exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ ⌈(v - a) / d⌉ - ⌈(u - a) / d⌉)
  have hu0 := Int.le_ceil ((u - a) / d)
  have hu1 := Int.ceil_lt_add_one ((u - a) / d)
  have hv0 := Int.le_ceil ((v - a) / d)
  have hv1 := Int.ceil_lt_add_one ((v - a) / d)
  have hdiff : (v - a) / (d : ℚ) - (u - a) / d = (v - u) / d := by ring
  rw [hcount]
  apply abs_lt.mpr
  constructor <;> linarith

def naturalResidueInterval (d a : ℕ) (u v : ℚ) : Finset ℕ :=
  (Finset.Ico ⌈u⌉₊ ⌈v⌉₊).filter (fun n => n % d = a % d)

theorem mem_naturalResidueInterval {d a n : ℕ} {u v : ℚ} :
    n ∈ naturalResidueInterval d a u v ↔ u ≤ (n : ℚ) ∧ (n : ℚ) < v ∧ n % d = a % d := by
  simp only [naturalResidueInterval, Finset.mem_filter, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
  tauto

theorem naturalResidueInterval_cast (d a : ℕ) {u v : ℚ} (hu : 0 ≤ u) :
    (naturalResidueInterval d a u v).image (fun n : ℕ => (n : ℤ)) =
      integerResidueInterval d (a : ℤ) u v := by
  ext z
  constructor
  · intro hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hnu, hnv, hmod⟩ := mem_naturalResidueInterval.mp hn
    apply mem_integerResidueInterval.mpr
    refine ⟨by simpa using hnu, by simpa using hnv, ?_⟩
    exact_mod_cast hmod
  · intro hz
    obtain ⟨hzu, hzv, hmod⟩ := mem_integerResidueInterval.mp hz
    have hzQ : (0 : ℚ) ≤ (z : ℚ) := hu.trans hzu
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast hzQ
    have hzcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
    apply Finset.mem_image.mpr
    refine ⟨z.toNat, mem_naturalResidueInterval.mpr ⟨?_, ?_, ?_⟩, hzcast⟩
    · have hcast : (z.toNat : ℚ) = (z : ℚ) := by exact_mod_cast hzcast
      rwa [hcast]
    · have hcast : (z.toNat : ℚ) = (z : ℚ) := by exact_mod_cast hzcast
      rwa [hcast]
    · rw [← hzcast] at hmod
      exact_mod_cast hmod

theorem naturalResidueInterval_card (d a : ℕ) {u v : ℚ} (hu : 0 ≤ u) :
    (naturalResidueInterval d a u v).card = (integerResidueInterval d (a : ℤ) u v).card := by
  rw [← naturalResidueInterval_cast d a hu, Finset.card_image_of_injective]
  exact Int.ofNat_injective

theorem naturalResidueInterval_error (d : ℕ) (hd : 0 < d) (a : ℕ) {u v : ℚ}
    (hu : 0 ≤ u) (huv : u ≤ v) :
    |((naturalResidueInterval d a u v).card : ℚ) - (v - u) / d| < 1 := by
  rw [naturalResidueInterval_card d a hu]
  exact integerResidueInterval_error d hd (a : ℤ) huv

theorem alternatingSum_map_mul {α : Type*} (xs : List α) (f : α → ℚ) (c : ℚ) :
    PhaseGrid.alternatingSum (xs.map (fun x => c * f x)) =
      c * PhaseGrid.alternatingSum (xs.map f) := by
  induction xs with
  | nil => simp [PhaseGrid.alternatingSum]
  | cons x xs ih => simp only [List.map_cons, PhaseGrid.alternatingSum, ih]; ring

theorem alternatingSum_rounding_error {α : Type*} (xs : List α) (f g : α → ℚ)
    (h : ∀ x ∈ xs, |f x - g x| ≤ 1) :
    |PhaseGrid.alternatingSum (xs.map f) - PhaseGrid.alternatingSum (xs.map g)| ≤ xs.length := by
  induction xs with
  | nil => simp [PhaseGrid.alternatingSum]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ih' := ih (fun y hy => h y (by simp [hy]))
    have htri := abs_add_le (f x - g x)
      (-(PhaseGrid.alternatingSum (xs.map f) - PhaseGrid.alternatingSum (xs.map g)))
    have heq : PhaseGrid.alternatingSum ((x :: xs).map f) -
        PhaseGrid.alternatingSum ((x :: xs).map g) = (f x - g x) +
          (-(PhaseGrid.alternatingSum (xs.map f) - PhaseGrid.alternatingSum (xs.map g))) := by
      simp only [List.map_cons, PhaseGrid.alternatingSum]
      ring
    rw [heq]
    rw [abs_neg] at htri
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

noncomputable def intervalResidueCount (d a : ℕ) (P : ℚ) (p : PhaseGrid.Interval) : ℚ :=
  (naturalResidueInterval d a (P * p.1) (P * p.2)).card

/-- Summing signed leaf counts costs at most one rounding error per leaf. -/
theorem alternatingIntervalCount_error (d : ℕ) (hd : 0 < d) (a : ℕ) (P : ℚ) (hP : 0 ≤ P)
    (ps : List PhaseGrid.Interval) (hps : ∀ p ∈ ps, 0 ≤ p.1 ∧ p.1 ≤ p.2) :
    |PhaseGrid.alternatingSum (ps.map (intervalResidueCount d a P)) -
      (P / d) * PhaseGrid.alternatingSum (ps.map (fun p => p.2 - p.1))| ≤ ps.length := by
  have h := alternatingSum_rounding_error ps (intervalResidueCount d a P)
    (fun p => (P / d) * (p.2 - p.1)) (by
      intro p hp
      have hb := hps p hp
      have herror := naturalResidueInterval_error d hd a
        (mul_nonneg hP hb.1) (mul_le_mul_of_nonneg_left hb.2 hP)
      have heq : (P * p.2 - P * p.1) / (d : ℚ) = (P / d) * (p.2 - p.1) := by ring
      simpa only [intervalResidueCount, heq] using herror.le)
  rwa [alternatingSum_map_mul] at h

theorem alternatingSum_append (xs ys : List ℚ) :
    PhaseGrid.alternatingSum (xs ++ ys) = PhaseGrid.alternatingSum xs +
      (-1 : ℚ) ^ xs.length * PhaseGrid.alternatingSum ys := by
  induction xs with
  | nil => simp [PhaseGrid.alternatingSum]
  | cons x xs ih =>
    simp only [List.cons_append, PhaseGrid.alternatingSum, ih, List.length_cons, pow_succ]
    ring

theorem le_maxLength_of_mem {xs : List ℚ} {x : ℚ} (hx : x ∈ xs) : x ≤ PhaseGrid.maxLength xs := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

theorem partialIntervals_length (r n : ℕ) :
    (PhaseGrid.partialIntervals r n).length = 3 ^ r + 2 * min n (3 ^ r) := by
  have hlen : ∀ ps : List PhaseGrid.Interval,
      (ps.flatMap (fun p => PhaseGrid.childrenList p ((PhaseGrid.Mesh.sequence r).nextCuts p))).length =
        3 * ps.length := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons, List.length_append, show
        (PhaseGrid.childrenList p ((PhaseGrid.Mesh.sequence r).nextCuts p)).length = 3 from rfl,
        ih, List.length_cons]
      omega
  rw [PhaseGrid.partialIntervals, List.length_append, hlen, List.length_take,
    List.length_drop, PhaseGrid.orderedIntervals_length]
  by_cases hn : n ≤ 3 ^ r
  · rw [min_eq_left hn]
    omega
  · rw [min_eq_right (by omega : 3 ^ r ≤ n)]
    omega

theorem cursorIntervals_length (C : PhaseGrid.Cursor) :
    (PhaseGrid.partialIntervals C.round C.offset).length = C.phases.card := by
  rw [partialIntervals_length, min_eq_left C.bound.le, C.phases_card]

noncomputable def prefixIntervals (C : PhaseGrid.Cursor) (j : Fin C.phases.card) (t : ℚ) : List PhaseGrid.Interval :=
  let ps := PhaseGrid.partialIntervals C.round C.offset
  let p := ps[j.val]'(by rw [cursorIntervals_length]; exact j.isLt)
  ps.take j.val ++ [(p.1, p.1 + t)]

theorem prefixIntervals_length (C : PhaseGrid.Cursor) (j : Fin C.phases.card) (t : ℚ) :
    (prefixIntervals C j t).length ≤ C.phases.card := by
  simp only [prefixIntervals, List.length_append, List.length_take, List.length_cons,
    List.length_nil, cursorIntervals_length, min_eq_left j.isLt.le]
  exact j.isLt

theorem cursor_interval_left (C : PhaseGrid.Cursor) {p : PhaseGrid.Interval}
    (hp : p ∈ PhaseGrid.partialIntervals C.round C.offset) : (1 : ℚ) ≤ p.1 := by
  have hphase : p.1 ∈ C.phases := by
    change p.1 ∈ (PhaseGrid.Mesh.sequence C.round).partialPhases
      ((PhaseGrid.Mesh.sequence C.round).parentPrefix C.offset)
    rw [← PhaseGrid.partialIntervals_phases]
    exact Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩
  exact (C.phases_dyadic p.1 hphase).1

theorem prefixIntervals_bounds (C : PhaseGrid.Cursor) (j : Fin C.phases.card) {t : ℚ} (ht : 0 ≤ t) :
    ∀ p ∈ prefixIntervals C j t, 0 ≤ p.1 ∧ p.1 ≤ p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · have hp' := List.take_subset _ _ hp
    have hleft := cursor_interval_left C hp'
    have hpos := PhaseGrid.partialIntervals_positive C.round C.offset p hp'
    exact ⟨by linarith, hpos.le⟩
  · have hp' := List.mem_singleton.mp hp
    subst p
    have hleft := cursor_interval_left C (List.getElem_mem (by rw [cursorIntervals_length]; exact j.isLt))
    exact ⟨by dsimp; linarith, by dsimp; linarith⟩

theorem prefixIntervals_alternating_bound (C : PhaseGrid.Cursor) (j : Fin C.phases.card)
    {t : ℚ} (ht0 : 0 ≤ t)
    (ht : t ≤ ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).2 -
        ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).1) :
    |PhaseGrid.alternatingSum ((prefixIntervals C j t).map (fun p => p.2 - p.1))| ≤
      21 / (C.phases.card : ℚ) := by
  have hwidths : (PhaseGrid.partialIntervals C.round C.offset).map (fun p => p.2 - p.1) = C.widths :=
    PhaseGrid.partialIntervals_widths C.round C.offset
  have hwidthLength : C.widths.length = C.phases.card := by
    rw [← hwidths, List.length_map, cursorIntervals_length]
  have hmem : ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).2 -
        ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).1 ∈ C.widths := by
    rw [← hwidths]
    exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
  have hmax : |t| ≤ PhaseGrid.maxLength C.widths := by
    rw [abs_of_nonneg ht0]
    exact ht.trans (le_maxLength_of_mem hmem)
  have hbound := C.partial_alternatingPrefix_bound j.val hmax
  simpa only [prefixIntervals, List.map_append, List.map_take, hwidths,
    alternatingSum_append, List.length_take, hwidthLength, min_eq_left j.isLt.le,
    List.map_cons, List.map_nil, PhaseGrid.alternatingSum, sub_zero, add_sub_cancel_left] using hbound

/-- Every actual grid prefix has uniform signed residue discrepancy `O(P/(dm)+m)`. -/
theorem cursor_prefix_signed_count_bound (C : PhaseGrid.Cursor) (j : Fin C.phases.card)
    (d : ℕ) (hd : 0 < d) (a : ℕ) (P : ℚ) (hP : 0 ≤ P) {t : ℚ} (ht0 : 0 ≤ t)
    (ht : t ≤ ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).2 -
        ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).1) :
    |PhaseGrid.alternatingSum ((prefixIntervals C j t).map (intervalResidueCount d a P))| ≤
      21 * P / ((d : ℚ) * C.phases.card) + C.phases.card := by
  have herror := alternatingIntervalCount_error d hd a P hP (prefixIntervals C j t)
    (prefixIntervals_bounds C j ht0)
  have hlength : ((prefixIntervals C j t).length : ℚ) ≤ C.phases.card := by
    exact_mod_cast prefixIntervals_length C j t
  have hcont := prefixIntervals_alternating_bound C j ht0 ht
  have hfactor : (0 : ℚ) ≤ P / d := div_nonneg hP (Nat.cast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hcont hfactor
  have htri := abs_add_le
    (PhaseGrid.alternatingSum ((prefixIntervals C j t).map (intervalResidueCount d a P)) -
      P / d * PhaseGrid.alternatingSum ((prefixIntervals C j t).map (fun p => p.2 - p.1)))
    (P / d * PhaseGrid.alternatingSum ((prefixIntervals C j t).map (fun p => p.2 - p.1)))
  rw [sub_add_cancel, abs_mul, abs_of_nonneg hfactor] at htri
  have heq : P / (d : ℚ) * (21 / (C.phases.card : ℚ)) =
      21 * P / ((d : ℚ) * C.phases.card) := by ring
  rw [heq] at hmul
  linarith

theorem chain_pairwise_separated (ps : List PhaseGrid.Interval)
    (hchain : ps.IsChain (fun p q => p.2 = q.1))
    (hleft : ps.Pairwise (fun p q => p.1 ≤ q.1)) :
    ps.Pairwise (fun p q => p.2 ≤ q.1) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    cases ps with
    | nil => simp
    | cons q ps =>
      have hpq := (List.isChain_cons_cons.mp hchain).1
      have htail := (List.isChain_cons_cons.mp hchain).2
      have hleftTail := (List.pairwise_cons.mp hleft).2
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih htail hleftTail⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hpq.le
      · exact hpq.le.trans ((List.pairwise_cons.mp hleftTail).1 t ht)

theorem partialIntervals_pairwise (C : PhaseGrid.Cursor) :
    (PhaseGrid.partialIntervals C.round C.offset).Pairwise (fun p q => p.2 ≤ q.1) := by
  apply chain_pairwise_separated _ (PhaseGrid.partialIntervals_chain _ _)
  exact List.pairwise_map.mp ((PhaseGrid.partialIntervals_lefts_pairwise C.round C.offset).imp
    (fun h => le_of_lt h))

theorem count_left_endpoints_on_leaf (ps : List PhaseGrid.Interval)
    (hpositive : ∀ p ∈ ps, p.1 < p.2)
    (hseparated : ps.Pairwise (fun p q => p.2 ≤ q.1))
    (hnodup : (ps.map Prod.fst).Nodup) (j : Fin ps.length) {u : ℚ}
    (hlo : (ps[j.val]).1 ≤ u) (hhi : u < (ps[j.val]).2) :
    (((ps.map Prod.fst).toFinset).filter (· ≤ u)).card = j.val + 1 := by
  have hfilter : ((ps.map Prod.fst).toFinset).filter (· ≤ u) =
      ((ps.map Prod.fst).take (j.val + 1)).toFinset := by
    ext a
    constructor
    · intro ha
      obtain ⟨ha, hau⟩ := Finset.mem_filter.mp ha
      obtain ⟨p, hp, hpa⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.mp hp
      have hij : i ≤ j.val := by
        by_contra hij
        have hsep := List.pairwise_iff_getElem.mp hseparated j.val i j.isLt hi (by omega)
        rw [hip] at hsep
        linarith
      apply List.mem_toFinset.mpr
      apply List.mem_iff_getElem.mpr
      refine ⟨i, ?_, ?_⟩
      · rw [List.length_take, List.length_map]
        exact lt_min (by omega) hi
      · simpa only [List.getElem_take, List.getElem_map, hip] using hpa
    · intro ha
      obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha)
      have hiLength : i < ps.length := by
        have hi' := hi
        rw [List.length_take, List.length_map] at hi'
        exact (lt_min_iff.mp hi').2
      have hij : i ≤ j.val := by
        have hi' := hi
        rw [List.length_take] at hi'
        have := (lt_min_iff.mp hi').1
        omega
      have hia' : (ps[i]).1 = a := by simpa only [List.getElem_take, List.getElem_map] using hia
      apply Finset.mem_filter.mpr
      refine ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨ps[i], List.getElem_mem hiLength, hia'⟩), ?_⟩
      by_cases hijeq : i = j.val
      · subst i
        rwa [← hia']
      · have hsep := List.pairwise_iff_getElem.mp hseparated i j.val hiLength j.isLt (by omega)
        have hpos := hpositive ps[i] (List.getElem_mem hiLength)
        linarith
  rw [hfilter, List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup hnodup),
    List.length_take, List.length_map, min_eq_left (by have := j.isLt; omega)]

theorem cursor_leafIndex_on_interval (C : PhaseGrid.Cursor) (j : Fin C.phases.card) {u : ℚ}
    (hlo : ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).1 ≤ u)
    (hhi : u < ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).2) :
    ((C.phases.filter (· ≤ u)).card - 1) = j.val := by
  let ps := PhaseGrid.partialIntervals C.round C.offset
  have hset : (ps.map Prod.fst).toFinset = C.phases := by
    change _ = (PhaseGrid.Mesh.sequence C.round).partialPhases
      ((PhaseGrid.Mesh.sequence C.round).parentPrefix C.offset)
    rw [← PhaseGrid.partialIntervals_phases]
    ext a
    simp [ps]
  have hcount := count_left_endpoints_on_leaf ps (PhaseGrid.partialIntervals_positive _ _)
    (partialIntervals_pairwise C) (PhaseGrid.partialIntervals_lefts_pairwise _ _).nodup
    ⟨j.val, by rw [cursorIntervals_length]; exact j.isLt⟩ hlo hhi
  rw [hset] at hcount
  change (C.phases.filter (· ≤ u)).card = j.val + 1 at hcount
  omega

theorem evolution_leafIndex_on_interval (k : ℕ)
    (j : Fin (PhaseGrid.evolution.phases k).card) {u : ℚ}
    (hlo : ((PhaseGrid.partialIntervals (PhaseGrid.Cursor.sequence (PhaseGrid.completedSplits k)).round
      (PhaseGrid.Cursor.sequence (PhaseGrid.completedSplits k)).offset)[j.val]'(by
        rw [cursorIntervals_length]; exact j.isLt)).1 ≤ u)
    (hhi : u < ((PhaseGrid.partialIntervals (PhaseGrid.Cursor.sequence (PhaseGrid.completedSplits k)).round
      (PhaseGrid.Cursor.sequence (PhaseGrid.completedSplits k)).offset)[j.val]'(by
        rw [cursorIntervals_length]; exact j.isLt)).2) :
    PhaseGrid.evolution.leafIndex k u = j.val :=
  cursor_leafIndex_on_interval (PhaseGrid.Cursor.sequence (PhaseGrid.completedSplits k)) j hlo hhi

theorem evolution_nominalAt_on_interval (k : ℕ)
    (j : Fin (PhaseGrid.evolution.phases k).card) {u : ℚ}
    (hlo : ((PhaseGrid.partialIntervals (PhaseGrid.Cursor.sequence (PhaseGrid.completedSplits k)).round
      (PhaseGrid.Cursor.sequence (PhaseGrid.completedSplits k)).offset)[j.val]'(by
        rw [cursorIntervals_length]; exact j.isLt)).1 ≤ u)
    (hhi : u < ((PhaseGrid.partialIntervals (PhaseGrid.Cursor.sequence (PhaseGrid.completedSplits k)).round
      (PhaseGrid.Cursor.sequence (PhaseGrid.completedSplits k)).offset)[j.val]'(by
        rw [cursorIntervals_length]; exact j.isLt)).2) :
    PhaseGrid.evolution.nominalAt k u = if (k + j.val) % 2 = 0 then .red else .blue := by
  unfold PhaseEvolution.nominalAt
  rw [evolution_leafIndex_on_interval k j hlo hhi]

noncomputable def coloredPoints (d a : ℕ) (P : ℚ) (e : ℕ) : List PhaseGrid.Interval → Finset ℕ
  | [] => ∅
  | p :: ps => if e % 2 = 0 then
      naturalResidueInterval d a (P * p.1) (P * p.2) ∪ coloredPoints d a P (e + 1) ps
    else coloredPoints d a P (e + 1) ps

theorem coloredPoints_subset_intervals (d a : ℕ) (P : ℚ) (e : ℕ) (ps : List PhaseGrid.Interval)
    {n : ℕ} (hn : n ∈ coloredPoints d a P e ps) :
    ∃ p ∈ ps, n ∈ naturalResidueInterval d a (P * p.1) (P * p.2) := by
  induction ps generalizing e with
  | nil => simp [coloredPoints] at hn
  | cons p ps ih =>
    by_cases he : e % 2 = 0
    · rw [coloredPoints, ite_eq_left he] at hn
      rcases Finset.mem_union.mp hn with hn | hn
      · exact ⟨p, by simp, hn⟩
      · obtain ⟨q, hq, hn⟩ := ih (e + 1) hn
        exact ⟨q, by simp [hq], hn⟩
    · rw [coloredPoints, ite_eq_right he] at hn
      obtain ⟨q, hq, hn⟩ := ih (e + 1) hn
      exact ⟨q, by simp [hq], hn⟩

theorem coloredPoints_periodic (d a : ℕ) (P : ℚ) (e : ℕ) (ps : List PhaseGrid.Interval) :
    coloredPoints d a P (e + 2) ps = coloredPoints d a P e ps := by
  induction ps generalizing e with
  | nil => rfl
  | cons p ps ih =>
    have hmod : (e + 2) % 2 = e % 2 := by omega
    simp only [coloredPoints, hmod, show e + 2 + 1 = (e + 1) + 2 by omega, ih]

theorem coloredPoints_first_disjoint (d a : ℕ) (P : ℚ) (hP : 0 ≤ P)
    (p : PhaseGrid.Interval) (ps : List PhaseGrid.Interval)
    (hsep : ∀ q ∈ ps, p.2 ≤ q.1) (e : ℕ) :
    Disjoint (naturalResidueInterval d a (P * p.1) (P * p.2)) (coloredPoints d a P e ps) := by
  apply Finset.disjoint_left.mpr
  intro n hn hpTail
  obtain ⟨q, hq, hnq⟩ := coloredPoints_subset_intervals d a P e ps hpTail
  have hnp := mem_naturalResidueInterval.mp hn
  have hnq' := mem_naturalResidueInterval.mp hnq
  have h := mul_le_mul_of_nonneg_left (hsep q hq) hP
  linarith

theorem coloredPoints_difference (d a : ℕ) (P : ℚ) (hP : 0 ≤ P)
    (ps : List PhaseGrid.Interval) (hsep : ps.Pairwise (fun p q => p.2 ≤ q.1)) :
    ((coloredPoints d a P 0 ps).card : ℚ) - (coloredPoints d a P 1 ps).card =
      PhaseGrid.alternatingSum (ps.map (intervalResidueCount d a P)) := by
  induction ps with
  | nil => simp [coloredPoints, PhaseGrid.alternatingSum]
  | cons p ps ih =>
    have hpair := List.pairwise_cons.mp hsep
    have hdisj := coloredPoints_first_disjoint d a P hP p ps hpair.1 1
    have ih' := ih hpair.2
    simp only [coloredPoints, Nat.zero_mod, Nat.reduceAdd, Nat.reduceMod, Nat.one_ne_zero, ite_true, ite_false,
      coloredPoints_periodic d a P 0 ps, List.map_cons, PhaseGrid.alternatingSum]
    rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    change _ = intervalResidueCount d a P p - _
    dsimp [intervalResidueCount]
    linarith

theorem coloredPoints_sum (d a : ℕ) (P : ℚ) (hP : 0 ≤ P)
    (ps : List PhaseGrid.Interval) (hsep : ps.Pairwise (fun p q => p.2 ≤ q.1)) :
    ((coloredPoints d a P 0 ps).card : ℚ) + (coloredPoints d a P 1 ps).card =
      (ps.map (intervalResidueCount d a P)).sum := by
  induction ps with
  | nil => simp [coloredPoints]
  | cons p ps ih =>
    have hpair := List.pairwise_cons.mp hsep
    have hdisj := coloredPoints_first_disjoint d a P hP p ps hpair.1 1
    have ih' := ih hpair.2
    simp only [coloredPoints, Nat.zero_mod, Nat.reduceAdd, Nat.reduceMod, Nat.one_ne_zero, ite_true, ite_false,
      coloredPoints_periodic d a P 0 ps, List.map_cons, List.sum_cons]
    rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    dsimp [intervalResidueCount]
    linarith

theorem sum_rounding_error {α : Type*} (xs : List α) (f g : α → ℚ)
    (h : ∀ x ∈ xs, |f x - g x| ≤ 1) : |(xs.map f).sum - (xs.map g).sum| ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ih' := ih (fun y hy => h y (by simp [hy]))
    have htri := abs_add_le (f x - g x) ((xs.map f).sum - (xs.map g).sum)
    have heq : ((x :: xs).map f).sum - ((x :: xs).map g).sum =
        (f x - g x) + ((xs.map f).sum - (xs.map g).sum) := by
      simp only [List.map_cons, List.sum_cons]
      ring
    rw [heq]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem intervalCount_sum_error (d : ℕ) (hd : 0 < d) (a : ℕ) (P : ℚ) (hP : 0 ≤ P)
    (ps : List PhaseGrid.Interval) (hps : ∀ p ∈ ps, 0 ≤ p.1 ∧ p.1 ≤ p.2) :
    |(ps.map (intervalResidueCount d a P)).sum -
      (P / d) * (ps.map (fun p => p.2 - p.1)).sum| ≤ ps.length := by
  have h := sum_rounding_error ps (intervalResidueCount d a P)
    (fun p => (P / d) * (p.2 - p.1)) (by
      intro p hp
      have hb := hps p hp
      have herror := naturalResidueInterval_error d hd a
        (mul_nonneg hP hb.1) (mul_le_mul_of_nonneg_left hb.2 hP)
      have heq : (P * p.2 - P * p.1) / (d : ℚ) = (P / d) * (p.2 - p.1) := by ring
      simpa only [intervalResidueCount, heq] using herror.le)
  simpa only [List.sum_map_mul_left] using h

theorem prefixIntervals_separated (C : PhaseGrid.Cursor) (j : Fin C.phases.card) (t : ℚ) :
    (prefixIntervals C j t).Pairwise (fun p q => p.2 ≤ q.1) := by
  let ps := PhaseGrid.partialIntervals C.round C.offset
  have hj : j.val < ps.length := by rw [cursorIntervals_length]; exact j.isLt
  have hpair := partialIntervals_pairwise C
  have htake := hpair.sublist (List.take_sublist (j.val + 1) ps)
  rw [List.take_succ_eq_append_getElem hj] at htake
  have hcross := (List.pairwise_append.mp htake).2.2
  apply List.pairwise_append.mpr
  refine ⟨hpair.sublist (List.take_sublist j.val ps), by simp, ?_⟩
  intro p hp q hq
  have hq' := List.mem_singleton.mp hq
  subst q
  exact hcross p hp ps[j.val] (by simp)

theorem prefix_color_count_bound (C : PhaseGrid.Cursor) (j : Fin C.phases.card)
    (d : ℕ) (hd : 0 < d) (a : ℕ) (P : ℚ) (hP : 0 ≤ P) {t : ℚ} (ht0 : 0 ≤ t)
    (ht : t ≤ ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).2 -
        ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).1) :
    max
      |((coloredPoints d a P 0 (prefixIntervals C j t)).card : ℚ) -
        P / (2 * d) * ((prefixIntervals C j t).map (fun p => p.2 - p.1)).sum|
      |((coloredPoints d a P 1 (prefixIntervals C j t)).card : ℚ) -
        P / (2 * d) * ((prefixIntervals C j t).map (fun p => p.2 - p.1)).sum| ≤
      21 * P / (2 * (d : ℚ) * C.phases.card) + C.phases.card := by
  have hsep := prefixIntervals_separated C j t
  have hdiff := coloredPoints_difference d a P hP _ hsep
  have hsum := coloredPoints_sum d a P hP _ hsep
  have hdiffBound := cursor_prefix_signed_count_bound C j d hd a P hP ht0 ht
  rw [← hdiff] at hdiffBound
  have hsumBound := intervalCount_sum_error d hd a P hP _ (prefixIntervals_bounds C j ht0)
  rw [← hsum] at hsumBound
  have hlength : ((prefixIntervals C j t).length : ℚ) ≤ C.phases.card := by
    exact_mod_cast prefixIntervals_length C j t
  have hdb := abs_le.mp hdiffBound
  have hsb := abs_le.mp hsumBound
  have hfactor : P / (2 * (d : ℚ)) = (P / d) / 2 := by ring
  have hbudget : 21 * P / (2 * (d : ℚ) * C.phases.card) =
      (21 * P / ((d : ℚ) * C.phases.card)) / 2 := by ring
  rw [hfactor, hbudget]
  apply max_le <;> apply abs_le.mpr <;> constructor <;> nlinarith

theorem interval_prefix_width_sum (ps : List PhaseGrid.Interval)
    (hchain : ps.IsChain (fun p q => p.2 = q.1)) {j : ℕ} (hj : j < ps.length) :
    ((ps.take j).map (fun p => p.2 - p.1)).sum = (ps[j]).1 - (ps.head?.map Prod.fst).getD 0 := by
  induction ps generalizing j with
  | nil => simp at hj
  | cons p ps ih =>
    cases j with
    | zero => simp
    | succ j =>
      cases ps with
      | nil => simp at hj
      | cons q ps =>
        have hpq := (List.isChain_cons_cons.mp hchain).1
        have htail := (List.isChain_cons_cons.mp hchain).2
        have hjtail : j < (q :: ps).length := by simpa using hj
        have ih' := ih htail hjtail
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ,
          List.head?_cons, Option.map_some, Option.getD_some] at ih' ⊢
        rw [ih']
        linarith

theorem refine_prefix_head_left (ps qs : List PhaseGrid.Interval)
    (cuts : PhaseGrid.Interval → PhaseGrid.Interval) :
    ((ps.flatMap (fun p => PhaseGrid.childrenList p (cuts p)) ++ qs).head?).map Prod.fst =
      (ps ++ qs).head?.map Prod.fst := by
  cases ps <;> simp [PhaseGrid.childrenList]

theorem cursorIntervals_head_left (C : PhaseGrid.Cursor) :
    (PhaseGrid.partialIntervals C.round C.offset).head?.map Prod.fst = some 1 := by
  have h := refine_prefix_head_left
    ((PhaseGrid.orderedIntervals C.round).take C.offset)
    ((PhaseGrid.orderedIntervals C.round).drop C.offset) (PhaseGrid.Mesh.sequence C.round).nextCuts
  rw [List.take_append_drop] at h
  exact h.trans (PhaseGrid.orderedIntervals_head_left C.round)

theorem prefixIntervals_width_sum (C : PhaseGrid.Cursor) (j : Fin C.phases.card) (t : ℚ) :
    ((prefixIntervals C j t).map (fun p => p.2 - p.1)).sum =
      ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
        rw [cursorIntervals_length]; exact j.isLt)).1 + t - 1 := by
  have hsum := interval_prefix_width_sum (PhaseGrid.partialIntervals C.round C.offset)
    (PhaseGrid.partialIntervals_chain _ _) (j := j.val) (by rw [cursorIntervals_length]; exact j.isLt)
  rw [cursorIntervals_head_left] at hsum
  simp only [Option.getD_some] at hsum
  simp only [prefixIntervals, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  rw [hsum]
  ring

theorem layer_count_error_from_grid (k d : ℕ) (hk : 0 < k) (hd : 0 < d) (P : ℚ) (hP : 0 ≤ P) :
    21 * P / ((d : ℚ) * (PhaseGrid.evolution.phases k).card) + (PhaseGrid.evolution.phases k).card ≤
      (21 * (540 + stageExponent 60) : ℚ) * P / ((d : ℚ) * k) + 2 * k + 1 := by
  let m := (PhaseGrid.evolution.phases k).card
  let C := 540 + stageExponent 60
  have hcount := PhaseGrid.layer_le_grid_count k
  have hupper := PhaseGrid.grid_count_le_layer k
  have hm : 0 < m := by dsimp [m]; rw [PhaseGrid.evolution_phases_card]; omega
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  have hkQ : (0 : ℚ) < k := by exact_mod_cast hk
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  have hscale : (k : ℚ) ≤ (C : ℚ) * m := by exact_mod_cast hcount
  have hratio : 21 * P / ((d : ℚ) * m) ≤ (21 * C : ℚ) * P / ((d : ℚ) * k) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hmul := mul_le_mul_of_nonneg_left hscale (by positivity : (0 : ℚ) ≤ 21 * P * d)
    nlinarith
  have hupperQ : (m : ℚ) ≤ 2 * k + 1 := by exact_mod_cast hupper
  have hsum := add_le_add hratio hupperQ
  dsimp [m, C] at hsum
  push_cast at hsum ⊢
  linarith

theorem coloredPoints_mem_index (d a : ℕ) (P : ℚ) (e : ℕ) (ps : List PhaseGrid.Interval) (n : ℕ) :
    n ∈ coloredPoints d a P e ps ↔ ∃ i : ℕ, ∃ hi : i < ps.length,
      (e + i) % 2 = 0 ∧ n ∈ naturalResidueInterval d a (P * (ps[i]).1) (P * (ps[i]).2) := by
  induction ps generalizing e with
  | nil => simp [coloredPoints]
  | cons p ps ih =>
    have hsplit : n ∈ coloredPoints d a P e (p :: ps) ↔
        (e % 2 = 0 ∧ n ∈ naturalResidueInterval d a (P * p.1) (P * p.2)) ∨
          n ∈ coloredPoints d a P (e + 1) ps := by
      by_cases he : e % 2 = 0 <;> simp [coloredPoints, he]
    rw [hsplit, ih]
    constructor
    · rintro (⟨he, hn⟩ | ⟨i, hi, he, hn⟩)
      · exact ⟨0, by simp, by simpa using he, by simpa using hn⟩
      · refine ⟨i + 1, by simpa using hi, ?_, ?_⟩
        · omega
        · simpa only [List.getElem_cons_succ] using hn
    · rintro ⟨i, hi, he, hn⟩
      cases i with
      | zero => exact Or.inl ⟨by simpa using he, by simpa using hn⟩
      | succ i =>
        refine Or.inr ⟨i, by simpa using hi, ?_, ?_⟩
        · omega
        · simpa only [List.getElem_cons_succ] using hn

theorem coloredPoints_modEq (d a : ℕ) (P : ℚ) (ps : List PhaseGrid.Interval) {e f : ℕ}
    (hef : e % 2 = f % 2) : coloredPoints d a P e ps = coloredPoints d a P f ps := by
  ext n
  rw [coloredPoints_mem_index, coloredPoints_mem_index]
  constructor <;> rintro ⟨i, hi, hmod, hn⟩ <;> exact ⟨i, hi, by omega, hn⟩

noncomputable def allPoints (d a : ℕ) (P : ℚ) : List PhaseGrid.Interval → Finset ℕ
  | [] => ∅
  | p :: ps => naturalResidueInterval d a (P * p.1) (P * p.2) ∪ allPoints d a P ps

theorem allPoints_mem (d a : ℕ) (P : ℚ) (ps : List PhaseGrid.Interval) (n : ℕ) :
    n ∈ allPoints d a P ps ↔ ∃ p ∈ ps, n ∈ naturalResidueInterval d a (P * p.1) (P * p.2) := by
  induction ps with
  | nil => simp [allPoints]
  | cons p ps ih => simp only [allPoints, Finset.mem_union, ih, List.mem_cons]; aesop

theorem coloredPoints_union (d a : ℕ) (P : ℚ) (e : ℕ) (ps : List PhaseGrid.Interval) :
    coloredPoints d a P e ps ∪ coloredPoints d a P (e + 1) ps = allPoints d a P ps := by
  ext n
  rw [Finset.mem_union, coloredPoints_mem_index, coloredPoints_mem_index, allPoints_mem]
  constructor
  · rintro (⟨i, hi, _, hn⟩ | ⟨i, hi, _, hn⟩) <;> exact ⟨ps[i], List.getElem_mem hi, hn⟩
  · rintro ⟨p, hp, hn⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    by_cases he : (e + i) % 2 = 0
    · exact Or.inl ⟨i, hi, he, hn⟩
    · exact Or.inr ⟨i, hi, by omega, hn⟩

theorem naturalResidueInterval_union (d a : ℕ) {u v w : ℚ} (huv : u ≤ v) (hvw : v ≤ w) :
    naturalResidueInterval d a u v ∪ naturalResidueInterval d a v w = naturalResidueInterval d a u w := by
  ext n
  simp only [Finset.mem_union, mem_naturalResidueInterval]
  constructor
  · rintro (⟨hlo, hhi, hmod⟩ | ⟨hlo, hhi, hmod⟩)
    · exact ⟨hlo, hhi.trans_le hvw, hmod⟩
    · exact ⟨huv.trans hlo, hhi, hmod⟩
  · rintro ⟨hlo, hhi, hmod⟩
    by_cases hn : (n : ℚ) < v
    · exact Or.inl ⟨hlo, hn, hmod⟩
    · exact Or.inr ⟨le_of_not_gt hn, hhi, hmod⟩

theorem allPoints_span (d a : ℕ) (P : ℚ) (hP : 0 ≤ P) (ps : List PhaseGrid.Interval)
    (hchain : ps.IsChain (fun p q => p.2 = q.1))
    (hps : ∀ p ∈ ps, 0 ≤ p.1 ∧ p.1 ≤ p.2) :
    allPoints d a P ps = naturalResidueInterval d a
      (P * (ps.head?.map Prod.fst).getD 0)
      (P * ((ps.head?.map Prod.fst).getD 0 + (ps.map (fun p => p.2 - p.1)).sum)) := by
  induction ps with
  | nil => simp [allPoints, naturalResidueInterval]
  | cons p ps ih =>
    cases ps with
    | nil =>
      have hend : p.1 + (p.2 - p.1) = p.2 := by ring
      simp [allPoints, hend]
    | cons q ps =>
      have hpq := (List.isChain_cons_cons.mp hchain).1
      have htail := (List.isChain_cons_cons.mp hchain).2
      have hps' : ∀ r ∈ q :: ps, 0 ≤ r.1 ∧ r.1 ≤ r.2 := fun r hr => hps r (by simp [hr])
      have ih' := ih htail hps'
      have hp := hps p (by simp)
      have hsumNonneg : (0 : ℚ) ≤ ((q :: ps).map (fun p => p.2 - p.1)).sum := by
        apply List.sum_nonneg
        intro x hx
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        exact sub_nonneg.mpr (hps' r hr).2
      have hglue := naturalResidueInterval_union d a
        (mul_le_mul_of_nonneg_left hp.2 hP)
        (show P * p.2 ≤ P * (q.1 + ((q :: ps).map (fun p => p.2 - p.1)).sum) by rw [hpq]; nlinarith)
      rw [allPoints, ih']
      simp only [List.head?_cons, Option.map_some, Option.getD_some]
      have hend : p.1 + ((p :: q :: ps).map (fun p => p.2 - p.1)).sum =
          q.1 + ((q :: ps).map (fun p => p.2 - p.1)).sum := by
        simp only [List.map_cons, List.sum_cons]
        linarith
      rw [hend]
      simpa only [hpq] using hglue

noncomputable def prefixEndpoint (C : PhaseGrid.Cursor) (j : Fin C.phases.card) (t : ℚ) : ℚ :=
  ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
    rw [cursorIntervals_length]; exact j.isLt)).1 + t

theorem prefixIntervals_head_left (C : PhaseGrid.Cursor) (j : Fin C.phases.card) (t : ℚ) :
    (prefixIntervals C j t).head?.map Prod.fst = some 1 := by
  let ps := PhaseGrid.partialIntervals C.round C.offset
  have hj : j.val < ps.length := by rw [cursorIntervals_length]; exact j.isLt
  have hhead : (prefixIntervals C j t).head?.map Prod.fst =
      (ps.take (j.val + 1)).head?.map Prod.fst := by
    rw [List.take_succ_eq_append_getElem hj]
    change ((ps.take j.val ++ [((ps[j.val]).1, (ps[j.val]).1 + t)]).head?).map Prod.fst = _
    rw [List.head?_append, List.head?_append]
    cases h : (ps.take j.val).head? <;> simp
  rw [List.head?_take, ite_eq_right (by omega : j.val + 1 ≠ 0)] at hhead
  exact hhead.trans (cursorIntervals_head_left C)

theorem prefixIntervals_chain (C : PhaseGrid.Cursor) (j : Fin C.phases.card) (t : ℚ) :
    (prefixIntervals C j t).IsChain (fun p q => p.2 = q.1) := by
  let ps := PhaseGrid.partialIntervals C.round C.offset
  have hj : j.val < ps.length := by rw [cursorIntervals_length]; exact j.isLt
  have hchain : ((ps.take (j.val + 1)) ++ ps.drop (j.val + 1)).IsChain (fun p q => p.2 = q.1) := by
    simpa only [List.take_append_drop] using PhaseGrid.partialIntervals_chain C.round C.offset
  have htake := hchain.left_of_append
  rw [List.take_succ_eq_append_getElem hj] at htake
  have hparts := List.isChain_append.mp htake
  apply List.IsChain.append hparts.1 (List.isChain_singleton _)
  intro p hp q hq
  have hq' : ((ps[j.val]).1, (ps[j.val]).1 + t) = q := by simpa using hq
  subst q
  exact hparts.2.2 p hp ps[j.val] (by simp)

theorem allPoints_prefix (C : PhaseGrid.Cursor) (j : Fin C.phases.card) {t : ℚ} (ht : 0 ≤ t)
    (d a : ℕ) (P : ℚ) (hP : 0 ≤ P) :
    allPoints d a P (prefixIntervals C j t) =
      naturalResidueInterval d a P (P * prefixEndpoint C j t) := by
  rw [allPoints_span d a P hP _ (prefixIntervals_chain C j t) (prefixIntervals_bounds C j ht),
    prefixIntervals_head_left, Option.getD_some, mul_one, prefixIntervals_width_sum]
  congr 1
  dsimp [prefixEndpoint]
  ring

theorem prefix_color_count_bound_any_offset (C : PhaseGrid.Cursor) (j : Fin C.phases.card)
    (d : ℕ) (hd : 0 < d) (a : ℕ) (P : ℚ) (hP : 0 ≤ P) (e : ℕ) {t : ℚ} (ht0 : 0 ≤ t)
    (ht : t ≤ ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).2 -
        ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).1) :
    |((coloredPoints d a P e (prefixIntervals C j t)).card : ℚ) -
      (P * prefixEndpoint C j t - P) / (2 * d)| ≤
        21 * P / (2 * (d : ℚ) * C.phases.card) + C.phases.card := by
  have hbound := prefix_color_count_bound C j d hd a P hP ht0 ht
  rw [prefixIntervals_width_sum] at hbound
  have htarget : P / (2 * (d : ℚ)) *
      (((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
        rw [cursorIntervals_length]; exact j.isLt)).1 + t - 1) =
        (P * prefixEndpoint C j t - P) / (2 * d) := by dsimp [prefixEndpoint]; ring
  rw [htarget] at hbound
  by_cases he : e % 2 = 0
  · rw [coloredPoints_modEq d a P _ (f := 0) (by simpa using he)]
    exact (le_max_left _ _).trans hbound
  · have he' : e % 2 = 1 % 2 := by omega
    rw [coloredPoints_modEq d a P _ he']
    exact (le_max_right _ _).trans hbound

theorem cursorIntervals_toFinset (C : PhaseGrid.Cursor) :
    (PhaseGrid.partialIntervals C.round C.offset).toFinset = C.leaves := by
  let M := PhaseGrid.Mesh.sequence C.round
  let ps := PhaseGrid.orderedIntervals C.round
  let P := (ps.take C.offset).toFinset
  let S := (ps.drop C.offset).toFinset
  have hprefix : M.parentPrefix C.offset = P := PhaseGrid.parentPrefix_eq_take _ _
  have hUnion : P ∪ S = M.leaves := by
    rw [← List.toFinset_append, List.take_append_drop, PhaseGrid.orderedIntervals_toFinset]
  have hnd : ps.Nodup := List.Nodup.of_map Prod.fst (PhaseGrid.ordered_lefts_pairwise C.round).nodup
  have hlistDisjoint := List.disjoint_take_drop (m := C.offset) (n := C.offset) hnd le_rfl
  have hDisjoint : Disjoint P S := by
    apply Finset.disjoint_left.mpr
    intro p hpP hpS
    exact List.disjoint_left.mp hlistDisjoint (List.mem_toFinset.mp hpP) (List.mem_toFinset.mp hpS)
  have hSuffix : S = M.leaves \ P := by
    ext p
    constructor
    · intro hp
      apply Finset.mem_sdiff.mpr
      refine ⟨?_, ?_⟩
      · rw [← hUnion]
        exact Finset.mem_union_right _ hp
      · intro hpP
        exact Finset.disjoint_left.mp hDisjoint hpP hp
    · intro hp
      have hp' := Finset.mem_sdiff.mp hp
      rw [← hUnion] at hp'
      exact (Finset.mem_union.mp hp'.1).resolve_left hp'.2
  have hChildren : ((ps.take C.offset).flatMap (fun p => PhaseGrid.childrenList p (M.nextCuts p))).toFinset =
      PhaseGrid.refinedLeaves P M.nextCuts := by
    rw [PhaseGrid.flatMap_toFinset]
    apply Finset.biUnion_congr rfl
    intro p hp
    simp [PhaseGrid.childrenList, PhaseGrid.children]
  rw [PhaseGrid.partialIntervals, List.toFinset_append, hChildren]
  change PhaseGrid.refinedLeaves P M.nextCuts ∪ S =
    (M.leaves \ M.parentPrefix C.offset) ∪ PhaseGrid.refinedLeaves (M.parentPrefix C.offset) M.nextCuts
  rw [hprefix, hSuffix]
  exact Finset.union_comm _ _

theorem cursor_prefix_coordinates (C : PhaseGrid.Cursor) {u : ℚ} (hu1 : 1 ≤ u) (hu2 : u < 2) :
    ∃ j : Fin C.phases.card, ∃ t : ℚ, 0 ≤ t ∧
      t ≤ ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
        rw [cursorIntervals_length]; exact j.isLt)).2 -
          ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
        rw [cursorIntervals_length]; exact j.isLt)).1 ∧ prefixEndpoint C j t = u := by
  obtain ⟨p, hp, hpu, hup⟩ :=
    (PhaseGrid.Mesh.sequence C.round).partialLeaves_cover
      ((PhaseGrid.Mesh.sequence C.round).parentPrefix C.offset) u hu1 hu2
  change p ∈ C.leaves at hp
  rw [← cursorIntervals_toFinset] at hp
  obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hp)
  let j : Fin C.phases.card := ⟨i, by rwa [cursorIntervals_length] at hi⟩
  refine ⟨j, u - p.1, sub_nonneg.mpr hpu, ?_, ?_⟩
  · change u - p.1 ≤ (PhaseGrid.partialIntervals C.round C.offset)[i].2 -
      (PhaseGrid.partialIntervals C.round C.offset)[i].1
    rw [hip]
    linarith
  · dsimp [prefixEndpoint, j]
    rw [hip]
    ring

theorem prefixIntervals_length_eq (C : PhaseGrid.Cursor) (j : Fin C.phases.card) (t : ℚ) :
    (prefixIntervals C j t).length = j.val + 1 := by
  simp only [prefixIntervals, List.length_append, List.length_take, List.length_cons,
    List.length_nil, cursorIntervals_length, min_eq_left j.isLt.le]

theorem prefix_interval_in_original (C : PhaseGrid.Cursor) (j : Fin C.phases.card) {t : ℚ}
    (ht : t ≤ ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).2 -
        ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).1)
    (i : ℕ) (hi : i < (prefixIntervals C j t).length) {u : ℚ}
    (hlo : ((prefixIntervals C j t)[i]).1 ≤ u) (hhi : u < ((prefixIntervals C j t)[i]).2) :
    ((PhaseGrid.partialIntervals C.round C.offset)[i]'(by
      rw [cursorIntervals_length]; exact hi.trans_le (prefixIntervals_length C j t))).1 ≤ u ∧
    u < ((PhaseGrid.partialIntervals C.round C.offset)[i]'(by
      rw [cursorIntervals_length]; exact hi.trans_le (prefixIntervals_length C j t))).2 := by
  let ps := PhaseGrid.partialIntervals C.round C.offset
  have hj : j.val < ps.length := by rw [cursorIntervals_length]; exact j.isLt
  have htakeLength : (ps.take j.val).length = j.val := by
    rw [List.length_take, cursorIntervals_length, min_eq_left j.isLt.le]
  have hij : i ≤ j.val := by rw [prefixIntervals_length_eq] at hi; omega
  by_cases hij' : i < j.val
  · have heq : (prefixIntervals C j t)[i] = ps[i]'(by
        rw [cursorIntervals_length]; exact hi.trans_le (prefixIntervals_length C j t)) := by
      have hiTake : i < (ps.take j.val).length := by rwa [htakeLength]
      have hiAll : i < (ps.take j.val ++ [((ps[j.val]).1, (ps[j.val]).1 + t)]).length := hi
      calc
        (prefixIntervals C j t)[i] =
            (ps.take j.val ++ [((ps[j.val]).1, (ps[j.val]).1 + t)])[i]'hiAll := rfl
        _ = (ps.take j.val)[i] := List.getElem_append_left hiTake
        _ = ps[i] := List.getElem_take
    rw [heq] at hlo hhi
    exact ⟨hlo, hhi⟩
  · have hieq : i = j.val := by omega
    subst i
    have heq : (prefixIntervals C j t)[j.val] = ((ps[j.val]).1, (ps[j.val]).1 + t) := by
      have hiAll : j.val < (ps.take j.val ++ [((ps[j.val]).1, (ps[j.val]).1 + t)]).length := hi
      calc
        (prefixIntervals C j t)[j.val] =
            (ps.take j.val ++ [((ps[j.val]).1, (ps[j.val]).1 + t)])[j.val]'hiAll := rfl
        _ = [((ps[j.val]).1, (ps[j.val]).1 + t)][j.val - (ps.take j.val).length]'((by rw [htakeLength]; simp)) :=
          List.getElem_append_right (by rw [htakeLength])
        _ = _ := by simp only [htakeLength, Nat.sub_self, List.getElem_cons_zero]
    rw [heq] at hlo hhi
    exact ⟨hlo, by dsimp at hhi; linarith⟩

theorem colored_prefix_index (C : PhaseGrid.Cursor) (j : Fin C.phases.card)
    (d a : ℕ) (P : ℚ) (hP : 0 < P) (e : ℕ) {t : ℚ}
    (ht : t ≤ ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).2 -
        ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).1)
    {n : ℕ} (hn : n ∈ coloredPoints d a P e (prefixIntervals C j t)) :
    ∃ i : ℕ, (e + i) % 2 = 0 ∧
      (C.phases.filter (· ≤ (n : ℚ) / P)).card - 1 = i := by
  obtain ⟨i, hi, hmod, hmem⟩ := (coloredPoints_mem_index d a P e _ n).mp hn
  have hb := mem_naturalResidueInterval.mp hmem
  have hlo : ((prefixIntervals C j t)[i]).1 ≤ (n : ℚ) / P :=
    (le_div_iff₀ hP).mpr (by nlinarith [hb.1])
  have hhi : (n : ℚ) / P < ((prefixIntervals C j t)[i]).2 :=
    (div_lt_iff₀ hP).mpr (by nlinarith [hb.2.1])
  have hfull := prefix_interval_in_original C j ht i hi hlo hhi
  have hindex := cursor_leafIndex_on_interval C ⟨i, hi.trans_le (prefixIntervals_length C j t)⟩
    hfull.1 hfull.2
  exact ⟨i, hmod, hindex⟩

theorem colored_prefix_nominalAt (k : ℕ) (C : PhaseGrid.Cursor)
    (hphases : C.phases = PhaseGrid.evolution.phases k) (j : Fin C.phases.card)
    (d a : ℕ) (P : ℚ) (hP : 0 < P) (e : ℕ) {t : ℚ}
    (ht : t ≤ ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).2 -
        ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).1)
    {n : ℕ} (hn : n ∈ coloredPoints d a P e (prefixIntervals C j t)) :
    PhaseGrid.evolution.nominalAt k ((n : ℚ) / P) = if e % 2 = k % 2 then .red else .blue := by
  obtain ⟨i, hmod, hindex⟩ := colored_prefix_index C j d a P hP e ht hn
  unfold PhaseEvolution.nominalAt PhaseEvolution.leafIndex
  rw [← hphases, hindex]
  by_cases he : e % 2 = k % 2
  · have hk : (k + i) % 2 = 0 := by omega
    simp [hk, he]
  · have hk : (k + i) % 2 ≠ 0 := by omega
    simp [hk, he]

theorem colored_prefix_as_nominalAt_filter (k : ℕ) (C : PhaseGrid.Cursor)
    (hphases : C.phases = PhaseGrid.evolution.phases k) (j : Fin C.phases.card)
    (d a : ℕ) (P : ℚ) (hP : 0 < P) (e : ℕ) {t : ℚ} (ht0 : 0 ≤ t)
    (ht : t ≤ ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).2 -
        ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).1) :
    coloredPoints d a P e (prefixIntervals C j t) =
      (naturalResidueInterval d a P (P * prefixEndpoint C j t)).filter
        (fun n : ℕ => PhaseGrid.evolution.nominalAt k ((n : ℚ) / P) =
          if e % 2 = k % 2 then .red else .blue) := by
  have hUnion := coloredPoints_union d a P e (prefixIntervals C j t)
  rw [allPoints_prefix C j ht0 d a P hP.le] at hUnion
  have hOther : (if (e + 1) % 2 = k % 2 then PrincipalColor.red else .blue) ≠
      (if e % 2 = k % 2 then .red else .blue) := by
    by_cases he : e % 2 = k % 2
    · have he' : (e + 1) % 2 ≠ k % 2 := by omega
      simp [he, he']
    · have he' : (e + 1) % 2 = k % 2 := by omega
      simp [he, he']
  ext n
  constructor
  · intro hn
    apply Finset.mem_filter.mpr
    refine ⟨?_, colored_prefix_nominalAt k C hphases j d a P hP e ht hn⟩
    rw [← hUnion]
    exact Finset.mem_union_left _ hn
  · intro hn
    have hn' := Finset.mem_filter.mp hn
    rw [← hUnion] at hn'
    rcases Finset.mem_union.mp hn'.1 with hn | hn
    · exact hn
    · have hcolor := colored_prefix_nominalAt k C hphases j d a P hP (e + 1) ht hn
      exact False.elim (hOther (hcolor.symm.trans hn'.2))

theorem nominalAt_prefix_count_bound (k : ℕ) (C : PhaseGrid.Cursor)
    (hphases : C.phases = PhaseGrid.evolution.phases k) (j : Fin C.phases.card)
    (d : ℕ) (hd : 0 < d) (a : ℕ) (P : ℚ) (hP : 0 < P) (color : PrincipalColor)
    {t : ℚ} (ht0 : 0 ≤ t)
    (ht : t ≤ ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).2 -
        ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).1) :
    |(((naturalResidueInterval d a P (P * prefixEndpoint C j t)).filter
        (fun n : ℕ => PhaseGrid.evolution.nominalAt k ((n : ℚ) / P) = color)).card : ℚ) -
        (P * prefixEndpoint C j t - P) / (2 * d)| ≤
      21 * P / (2 * (d : ℚ) * C.phases.card) + C.phases.card := by
  cases color with
  | red =>
    have heq := colored_prefix_as_nominalAt_filter k C hphases j d a P hP k ht0 ht
    have heq' : coloredPoints d a P k (prefixIntervals C j t) =
        (naturalResidueInterval d a P (P * prefixEndpoint C j t)).filter
          (fun n : ℕ => PhaseGrid.evolution.nominalAt k ((n : ℚ) / P) = .red) := by simpa using heq
    rw [← heq']
    exact prefix_color_count_bound_any_offset C j d hd a P hP.le k ht0 ht
  | blue =>
    have heq := colored_prefix_as_nominalAt_filter k C hphases j d a P hP (k + 1) ht0 ht
    have hne : (k + 1) % 2 ≠ k % 2 := by omega
    have heq' : coloredPoints d a P (k + 1) (prefixIntervals C j t) =
        (naturalResidueInterval d a P (P * prefixEndpoint C j t)).filter
          (fun n : ℕ => PhaseGrid.evolution.nominalAt k ((n : ℚ) / P) = .blue) := by
      simpa only [ite_eq_right hne] using heq
    rw [← heq']
    exact prefix_color_count_bound_any_offset C j d hd a P hP.le (k + 1) ht0 ht

theorem prefixEndpoint_bounds (C : PhaseGrid.Cursor) (j : Fin C.phases.card) {t : ℚ} (ht0 : 0 ≤ t)
    (ht : t ≤ ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).2 -
        ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).1) :
    1 ≤ prefixEndpoint C j t ∧ prefixEndpoint C j t ≤ 2 := by
  have hp : (PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt) ∈ C.leaves := by
    rw [← cursorIntervals_toFinset]
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  have hb := (PhaseGrid.Mesh.sequence C.round).partialLeaves_bounds
    ((PhaseGrid.Mesh.sequence C.round).prefix_subset C.offset) _ hp
  dsimp [prefixEndpoint]
  constructor <;> linarith

theorem nominalColor_eq_nominalAt_on_prefix (k : ℕ) (C : PhaseGrid.Cursor) (j : Fin C.phases.card)
    {t : ℚ} (ht0 : 0 ≤ t)
    (ht : t ≤ ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).2 -
        ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).1)
    {d a n : ℕ} (hn : n ∈ naturalResidueInterval d a ((2 : ℚ) ^ k)
      ((2 : ℚ) ^ k * prefixEndpoint C j t)) :
    PhaseGrid.evolution.nominalColor n = PhaseGrid.evolution.nominalAt k ((n : ℚ) / (2 : ℚ) ^ k) := by
  have hb := mem_naturalResidueInterval.mp hn
  have hend := prefixEndpoint_bounds C j ht0 ht
  have hlow : 2 ^ k ≤ n := by exact_mod_cast hb.1
  have hhigh : n < 2 ^ (k + 1) := by
    have hhighQ : (n : ℚ) < (2 : ℚ) ^ (k + 1) := by
      rw [pow_succ]
      nlinarith [show (0 : ℚ) < 2 ^ k by positivity]
    exact_mod_cast hhighQ
  have hlayer : PhaseEvolution.layer n = k := Nat.log_eq_of_pow_le_of_lt_pow hlow hhigh
  unfold PhaseEvolution.nominalColor PhaseEvolution.phase
  rw [hlayer]

theorem nominalColor_prefix_count_bound (k : ℕ) (C : PhaseGrid.Cursor)
    (hphases : C.phases = PhaseGrid.evolution.phases k) (j : Fin C.phases.card)
    (d : ℕ) (hd : 0 < d) (a : ℕ) (color : PrincipalColor) {t : ℚ} (ht0 : 0 ≤ t)
    (ht : t ≤ ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).2 -
        ((PhaseGrid.partialIntervals C.round C.offset)[j.val]'(by
      rw [cursorIntervals_length]; exact j.isLt)).1) :
    |(((naturalResidueInterval d a ((2 : ℚ) ^ k) ((2 : ℚ) ^ k * prefixEndpoint C j t)).filter
        (fun n => PhaseGrid.evolution.nominalColor n = color)).card : ℚ) -
        ((2 : ℚ) ^ k * prefixEndpoint C j t - (2 : ℚ) ^ k) / (2 * d)| ≤
      21 * (2 : ℚ) ^ k / (2 * (d : ℚ) * C.phases.card) + C.phases.card := by
  have heq : (naturalResidueInterval d a ((2 : ℚ) ^ k) ((2 : ℚ) ^ k * prefixEndpoint C j t)).filter
      (fun n => PhaseGrid.evolution.nominalColor n = color) =
      (naturalResidueInterval d a ((2 : ℚ) ^ k) ((2 : ℚ) ^ k * prefixEndpoint C j t)).filter
        (fun n : ℕ => PhaseGrid.evolution.nominalAt k ((n : ℚ) / (2 : ℚ) ^ k) = color) := by
    apply Finset.filter_congr
    intro n hn
    rw [nominalColor_eq_nominalAt_on_prefix k C j ht0 ht hn]
  rw [heq]
  exact nominalAt_prefix_count_bound k C hphases j d hd a _ (by positivity) color ht0 ht

theorem naturalResidueInterval_half_nat_endpoint (L X d a : ℕ) :
    naturalResidueInterval d a (L : ℚ) ((X : ℚ) - 1 / 2) =
      (Finset.Ico L X).filter (fun n => n % d = a % d) := by
  ext n
  simp only [mem_naturalResidueInterval, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨hlo, hhi, hmod⟩
    refine ⟨⟨by exact_mod_cast hlo, ?_⟩, hmod⟩
    have hnX : (n : ℚ) < X := by linarith
    exact_mod_cast hnX
  · rintro ⟨⟨hlo, hhi⟩, hmod⟩
    refine ⟨by exact_mod_cast hlo, ?_, hmod⟩
    have hnX : (n + 1 : ℕ) ≤ X := by omega
    have hnXQ : (n : ℚ) + 1 ≤ X := by exact_mod_cast hnX
    linarith

noncomputable def nominalResiduePrefix (k X d a : ℕ) (color : PrincipalColor) : Finset ℕ :=
  (Finset.Ico (2 ^ k) X).filter (fun n => n % d = a % d ∧ PhaseGrid.evolution.nominalColor n = color)

theorem nominalResiduePrefix_eq_filter (k X d a : ℕ) (color : PrincipalColor) :
    (naturalResidueInterval d a ((2 : ℚ) ^ k) ((X : ℚ) - 1 / 2)).filter
      (fun n => PhaseGrid.evolution.nominalColor n = color) = nominalResiduePrefix k X d a color := by
  have hcast : (2 : ℚ) ^ k = ((2 ^ k : ℕ) : ℚ) := by simp
  rw [hcast, naturalResidueInterval_half_nat_endpoint]
  simp only [nominalResiduePrefix, Finset.filter_filter]

/-- Actual nominal-color layer prefixes have uniform error over every positive modulus. -/
theorem nominalResiduePrefix_bound (k X d a : ℕ) (color : PrincipalColor) (hd : 0 < d)
    (hXlo : 2 ^ k ≤ X) (hXhi : X ≤ 2 ^ (k + 1)) :
    |((nominalResiduePrefix k X d a color).card : ℚ) - ((X : ℚ) - (2 : ℚ) ^ k) / (2 * d)| ≤
      21 * (2 : ℚ) ^ k / ((d : ℚ) * (PhaseGrid.evolution.phases k).card) +
        2 * (PhaseGrid.evolution.phases k).card := by
  let C := PhaseGrid.Cursor.sequence (PhaseGrid.completedSplits k)
  let P : ℚ := 2 ^ k
  have hP : 0 < P := by dsimp [P]; positivity
  have hphases : C.phases = PhaseGrid.evolution.phases k := rfl
  change |((nominalResiduePrefix k X d a color).card : ℚ) - ((X : ℚ) - P) / (2 * d)| ≤
    21 * P / ((d : ℚ) * C.phases.card) + 2 * C.phases.card
  by_cases hXP : X = 2 ^ k
  · rw [hXP]
    have hn : (0 : ℚ) ≤ 21 * P / ((d : ℚ) * C.phases.card) + 2 * C.phases.card := by positivity
    simpa only [nominalResiduePrefix, Finset.Ico_self, Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero, Nat.cast_pow, Nat.cast_ofNat, P, sub_self, zero_div, abs_zero] using hn
  · have hXstrict : 2 ^ k + 1 ≤ X := by omega
    have hXlower : P + 1 ≤ (X : ℚ) := by change (2 : ℚ) ^ k + 1 ≤ X; exact_mod_cast hXstrict
    have hXupper : (X : ℚ) ≤ 2 * P := by
      have hq : (X : ℚ) ≤ (2 : ℚ) ^ (k + 1) := by exact_mod_cast hXhi
      simpa only [pow_succ, mul_comm] using hq
    let u := ((X : ℚ) - 1 / 2) / P
    have hu1 : 1 ≤ u := by dsimp [u]; apply (one_le_div hP).mpr; linarith
    have hu2 : u < 2 := by dsimp [u]; apply (div_lt_iff₀ hP).mpr; linarith
    obtain ⟨j, t, ht0, ht, hEndpoint⟩ := cursor_prefix_coordinates C hu1 hu2
    have hphysical : P * prefixEndpoint C j t = (X : ℚ) - 1 / 2 := by
      rw [hEndpoint]
      dsimp [u]
      field_simp
    have hbound := nominalColor_prefix_count_bound k C hphases j d hd a color ht0 ht
    change |(((naturalResidueInterval d a P (P * prefixEndpoint C j t)).filter
        (fun n => PhaseGrid.evolution.nominalColor n = color)).card : ℚ) -
          (P * prefixEndpoint C j t - P) / (2 * d)| ≤
      21 * P / (2 * (d : ℚ) * C.phases.card) + C.phases.card at hbound
    rw [hphysical, nominalResiduePrefix_eq_filter] at hbound
    have hm1 : (1 : ℚ) ≤ C.phases.card := by
      have hc := C.phases_card
      have hpow : 0 < (3 : ℕ) ^ C.round := by positivity
      exact_mod_cast (by omega : 1 ≤ C.phases.card)
    have hd1 : (1 : ℚ) ≤ d := by exact_mod_cast hd
    have hshift : |(((X : ℚ) - 1 / 2) - P) / (2 * d) - ((X : ℚ) - P) / (2 * d)| ≤ 1 := by
      have heq : (((X : ℚ) - 1 / 2) - P) / (2 * d) - ((X : ℚ) - P) / (2 * d) =
          -(1 / (4 * d)) := by ring
      rw [heq, abs_neg, abs_of_nonneg (by positivity)]
      exact (div_le_one (by positivity : (0 : ℚ) < 4 * d)).mpr (by linarith)
    have htotal : |((nominalResiduePrefix k X d a color).card : ℚ) - ((X : ℚ) - P) / (2 * d)| ≤
        (21 * P / (2 * (d : ℚ) * C.phases.card) + C.phases.card) + 1 := by
      calc
        _ = |(((nominalResiduePrefix k X d a color).card : ℚ) - (((X : ℚ) - 1 / 2) - P) / (2 * d)) +
            ((((X : ℚ) - 1 / 2) - P) / (2 * d) - ((X : ℚ) - P) / (2 * d))| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add hbound hshift)
    have hnonneg : (0 : ℚ) ≤ 21 * P / (2 * (d : ℚ) * C.phases.card) := by positivity
    have hdouble : 21 * P / ((d : ℚ) * C.phases.card) + 2 * C.phases.card =
        2 * (21 * P / (2 * (d : ℚ) * C.phases.card) + C.phases.card) := by ring
    rw [hdouble]
    nlinarith

theorem nominalResiduePrefix_bound_layer (k X d a : ℕ) (color : PrincipalColor)
    (hk : 0 < k) (hd : 0 < d) (hXlo : 2 ^ k ≤ X) (hXhi : X ≤ 2 ^ (k + 1)) :
    |((nominalResiduePrefix k X d a color).card : ℚ) - ((X : ℚ) - (2 : ℚ) ^ k) / (2 * d)| ≤
      (21 * (540 + stageExponent 60) : ℚ) * (2 : ℚ) ^ k / ((d : ℚ) * k) + 4 * k + 2 := by
  have hbound := nominalResiduePrefix_bound k X d a color hd hXlo hXhi
  have hscale := layer_count_error_from_grid k d hk hd ((2 : ℚ) ^ k) (by positivity)
  have hupper : ((PhaseGrid.evolution.phases k).card : ℚ) ≤ 2 * k + 1 := by
    exact_mod_cast PhaseGrid.grid_count_le_layer k
  linarith

theorem nominalResiduePrefix_bound_layer_real (k X d a : ℕ) (color : PrincipalColor)
    (hk : 0 < k) (hd : 0 < d) (hXlo : 2 ^ k ≤ X) (hXhi : X ≤ 2 ^ (k + 1)) :
    |((nominalResiduePrefix k X d a color).card : ℝ) - ((X : ℝ) - (2 : ℝ) ^ k) / (2 * d)| ≤
      (21 * (540 + stageExponent 60) : ℝ) * (2 : ℝ) ^ k / ((d : ℝ) * k) + 4 * k + 2 := by
  have h := (Rat.cast_le (K := ℝ)).mpr
    (nominalResiduePrefix_bound_layer k X d a color hk hd hXlo hXhi)
  push_cast at h
  exact h

noncomputable def nominalPrefix (k X : ℕ) (color : PrincipalColor) : Finset ℕ :=
  (Finset.Ico (2 ^ k) X).filter (fun n => PhaseGrid.evolution.nominalColor n = color)

private theorem square_le_pow_two_add_four (n : ℕ) : (n + 4) ^ 2 ≤ 2 ^ (n + 4) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 4 = (n + 4) + 1 by omega, pow_succ (2 : ℕ) (n + 4)]
    have hscaled := Nat.mul_le_mul_left 2 ih
    have heq : 2 * (n + 4) ^ 2 = (n + 4 + 1) ^ 2 + (n ^ 2 + 6 * n + 7) := by ring
    omega

/-- The nominal count in every sufficiently large layer prefix has error `O(P/k)`. -/
theorem nominalPrefix_bound (k X : ℕ) (color : PrincipalColor) (hk : 4 ≤ k)
    (hXlo : 2 ^ k ≤ X) (hXhi : X ≤ 2 ^ (k + 1)) :
    |((nominalPrefix k X color).card : ℚ) - ((X : ℚ) - (2 : ℚ) ^ k) / 2| ≤
      (21 * (540 + stageExponent 60) + 6 : ℚ) * ((2 : ℚ) ^ k / k) := by
  have hbase : |((nominalPrefix k X color).card : ℚ) - ((X : ℚ) - (2 : ℚ) ^ k) / 2| ≤
      (21 * (540 + stageExponent 60) : ℚ) * (2 : ℚ) ^ k / k + 4 * k + 2 := by
    simpa only [nominalResiduePrefix, nominalPrefix, Nat.mod_one, Nat.zero_mod, true_and,
      Nat.cast_one, mul_one, one_mul] using
      nominalResiduePrefix_bound_layer k X 1 0 color (by omega) (by decide) hXlo hXhi
  have hsq : (k : ℚ) ^ 2 ≤ (2 : ℚ) ^ k := by
    have hnat := square_le_pow_two_add_four (k - 4)
    rw [Nat.sub_add_cancel hk] at hnat
    exact_mod_cast hnat
  have hkQ : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hratio : (k : ℚ) ≤ (2 : ℚ) ^ k / k :=
    (le_div_iff₀ hkQ).mpr (by simpa only [pow_two] using hsq)
  have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hfactor : (21 * (540 + stageExponent 60) : ℚ) * (2 : ℚ) ^ k / k =
      (21 * (540 + stageExponent 60) : ℚ) * ((2 : ℚ) ^ k / k) := by ring
  rw [hfactor] at hbase
  nlinarith

theorem nominalPrefix_bound_real (k X : ℕ) (color : PrincipalColor) (hk : 4 ≤ k)
    (hXlo : 2 ^ k ≤ X) (hXhi : X ≤ 2 ^ (k + 1)) :
    |((nominalPrefix k X color).card : ℝ) - ((X : ℝ) - (2 : ℝ) ^ k) / 2| ≤
      (21 * (540 + stageExponent 60) + 6 : ℝ) * ((2 : ℝ) ^ k / k) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (nominalPrefix_bound k X color hk hXlo hXhi)
  push_cast at h
  exact h

end NominalCounts
end Erdos197Density

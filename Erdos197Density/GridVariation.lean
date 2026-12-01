import Erdos197Density.GridLeaves

namespace Erdos197Density.PhaseGrid

def adjacentVariation : List ℚ → ℚ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => |a - b| + adjacentVariation (b :: rest)

def alternatingSum : List ℚ → ℚ
  | [] => 0
  | a :: rest => a - alternatingSum rest

def maxLength : List ℚ → ℚ
  | [] => 0
  | a :: rest => max a (maxLength rest)

theorem adjacentVariation_nonneg (xs : List ℚ) : 0 ≤ adjacentVariation xs := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b xs ih ih' =>
    exact add_nonneg (abs_nonneg _) (ih' b)

theorem maxLength_nonneg (xs : List ℚ) : 0 ≤ maxLength xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact le_trans ih (le_max_right _ _)

theorem maxLength_tail_le (a : ℚ) (xs : List ℚ) : maxLength xs ≤ maxLength (a :: xs) :=
  le_max_right _ _

/-- Pairing neighboring terms bounds an alternating sum by length variation. -/
theorem abs_alternatingSum_le (xs : List ℚ) :
    (∀ a ∈ xs, 0 ≤ a) → |alternatingSum xs| ≤ adjacentVariation xs + maxLength xs := by
  induction xs using List.twoStepInduction with
  | nil => intro hxs; simp [alternatingSum, adjacentVariation, maxLength]
  | singleton a =>
    intro hxs
    have ha := hxs a (by simp)
    simp [alternatingSum, adjacentVariation, maxLength, abs_of_nonneg ha, max_eq_left ha]
  | cons_cons a b xs ih ih' =>
    intro hxs
    have ih := ih (fun c hc => hxs c (by simp [hc]))
    have hsum : alternatingSum (a :: b :: xs) = (a - b) + alternatingSum xs := by
      simp only [alternatingSum]
      ring
    rw [hsum]
    have htri := abs_add_le (a - b) (alternatingSum xs)
    have hmax := (maxLength_tail_le b xs).trans (maxLength_tail_le a (b :: xs))
    have hvar : adjacentVariation xs ≤ adjacentVariation (b :: xs) := by
      cases xs with
      | nil => simp [adjacentVariation]
      | cons c xs => simpa only [adjacentVariation] using
          le_add_of_nonneg_left (abs_nonneg (b - c))
    simp only [adjacentVariation]
    linarith

theorem adjacentVariation_append_le (xs ys : List ℚ) :
    adjacentVariation xs ≤ adjacentVariation (xs ++ ys) := by
  induction xs using List.twoStepInduction with
  | nil => simpa only [List.nil_append, adjacentVariation] using adjacentVariation_nonneg ys
  | singleton a =>
    simpa only [adjacentVariation] using adjacentVariation_nonneg ([a] ++ ys)
  | cons_cons a b xs ih ih' =>
    have hb := ih' b
    simp only [List.cons_append] at hb
    simp only [List.cons_append, adjacentVariation]
    linarith

theorem maxLength_append_le (xs ys : List ℚ) : maxLength xs ≤ maxLength (xs ++ ys) := by
  induction xs with
  | nil => simpa only [List.nil_append, maxLength] using maxLength_nonneg ys
  | cons a xs ih =>
    simpa only [List.cons_append, maxLength] using max_le_max (le_refl a) ih

theorem abs_alternatingPrefix_le (xs : List ℚ) (hxs : ∀ a ∈ xs, 0 ≤ a) (n : ℕ) :
    |alternatingSum (xs.take n)| ≤ adjacentVariation xs + maxLength xs := by
  have h := abs_alternatingSum_le (xs.take n) (fun a ha => hxs a (List.take_subset _ _ ha))
  have hv := adjacentVariation_append_le (xs.take n) (xs.drop n)
  have hm := maxLength_append_le (xs.take n) (xs.drop n)
  rw [List.take_append_drop] at hv hm
  linarith

theorem abs_partial_alternatingPrefix_le (xs : List ℚ) (hxs : ∀ a ∈ xs, 0 ≤ a)
    (n : ℕ) {t : ℚ} (ht : |t| ≤ maxLength xs) :
    |alternatingSum (xs.take n) + (-1 : ℚ) ^ n * t| ≤
      adjacentVariation xs + 2 * maxLength xs := by
  have hpref := abs_alternatingPrefix_le xs hxs n
  have htri := abs_add_le (alternatingSum (xs.take n)) ((-1 : ℚ) ^ n * t)
  have hsign : |(-1 : ℚ) ^ n * t| = |t| := by rw [abs_mul, abs_pow]; norm_num
  rw [hsign] at htri
  linarith

theorem adjacentVariation_append_right_le (xs ys : List ℚ) :
    adjacentVariation ys ≤ adjacentVariation (xs ++ ys) := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton a =>
    cases ys with
    | nil => simp [adjacentVariation]
    | cons b ys =>
      simp only [List.cons_append, List.nil_append, adjacentVariation]
      have h := abs_nonneg (a - b)
      linarith
  | cons_cons a b xs ih ih' =>
    have hb := ih' b
    simp only [List.cons_append] at hb
    simp only [List.cons_append, adjacentVariation]
    have h := abs_nonneg (a - b)
    linarith

theorem maxLength_append_right_le (xs ys : List ℚ) : maxLength ys ≤ maxLength (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih.trans (maxLength_tail_le a _)

theorem maxLength_le {xs : List ℚ} {M : ℚ} (hM : 0 ≤ M) (hxs : ∀ a ∈ xs, a ≤ M) :
    maxLength xs ≤ M := by
  induction xs with
  | nil => exact hM
  | cons a xs ih =>
    exact max_le (hxs a (by simp)) (ih (fun b hb => hxs b (by simp [hb])))

theorem maxLength_append (xs ys : List ℚ) :
    maxLength (xs ++ ys) = max (maxLength xs) (maxLength ys) := by
  induction xs with
  | nil => simp [maxLength, max_eq_right (maxLength_nonneg ys)]
  | cons a xs ih => simp only [List.cons_append, maxLength, ih, max_assoc]

theorem adjacentVariation_append_bound (xs ys : List ℚ) :
    (∀ a ∈ xs, 0 ≤ a) → (∀ b ∈ ys, 0 ≤ b) →
      adjacentVariation (xs ++ ys) ≤ adjacentVariation xs + adjacentVariation ys +
        maxLength xs + maxLength ys := by
  induction xs using List.twoStepInduction with
  | nil =>
    intro hx hy
    simp only [List.nil_append, adjacentVariation, maxLength, zero_add, add_zero]
    have hm := maxLength_nonneg ys
    linarith
  | singleton a =>
    intro hx hy
    have ha := hx a (by simp)
    cases ys with
    | nil => simp [adjacentVariation, maxLength, ha]
    | cons b ys =>
      have hb := hy b (by simp)
      have hmax : b ≤ maxLength (b :: ys) := le_max_left _ _
      have hab : |a - b| ≤ a + b := by apply abs_le.mpr; constructor <;> linarith
      simp only [List.cons_append, List.nil_append, adjacentVariation]
      change |a - b| + adjacentVariation (b :: ys) ≤
        0 + adjacentVariation (b :: ys) + max a 0 + maxLength (b :: ys)
      rw [max_eq_left ha]
      linarith
  | cons_cons a b xs ih ih' =>
    intro hx hy
    have hb := ih' b (fun t ht => hx t (by simp [ht])) hy
    simp only [List.cons_append] at hb
    have hmax := maxLength_tail_le a (b :: xs)
    simp only [List.cons_append, adjacentVariation]
    linarith

structure LengthTriple where
  parent : ℚ
  left : ℚ
  middle : ℚ
  right : ℚ

def LengthTriple.children (t : LengthTriple) : List ℚ := [t.left, t.middle, t.right]

def ValidLengths (ε : ℚ) (t : LengthTriple) : Prop :=
  0 ≤ t.parent ∧ |t.left - t.parent / 3| ≤ ε * t.parent ∧
    |t.middle - t.parent / 3| ≤ 2 * ε * t.parent ∧
    |t.right - t.parent / 3| ≤ ε * t.parent

theorem internal_variation_le {ε : ℚ} {t : LengthTriple} (ht : ValidLengths ε t) :
    |t.left - t.middle| + |t.middle - t.right| ≤ 6 * ε * t.parent := by
  have ha := abs_le.mp ht.2.1
  have hb := abs_le.mp ht.2.2.1
  have hc := abs_le.mp ht.2.2.2
  have hab : |t.left - t.middle| ≤ 3 * ε * t.parent := by
    apply abs_le.mpr
    constructor <;> linarith
  have hbc : |t.middle - t.right| ≤ 3 * ε * t.parent := by
    apply abs_le.mpr
    constructor <;> linarith
  linarith

theorem junction_variation_le {ε : ℚ} {s t : LengthTriple}
    (hs : ValidLengths ε s) (ht : ValidLengths ε t) :
    |s.right - t.left| ≤ |s.parent - t.parent| / 3 + ε * (s.parent + t.parent) := by
  have hs' := abs_le.mp hs.2.2.2
  have ht' := abs_le.mp ht.2.1
  have hlo := neg_abs_le (s.parent - t.parent)
  have hhi := le_abs_self (s.parent - t.parent)
  apply abs_le.mpr
  constructor <;> nlinarith

def firstParent : List LengthTriple → ℚ
  | [] => 0
  | t :: _ => t.parent

/-- Near-trisection contracts old junction errors and adds a summable local error. -/
theorem refined_variation_with_endpoint (ε : ℚ) (hε : 0 ≤ ε) (ts : List LengthTriple)
    (hvalid : ∀ t ∈ ts, ValidLengths ε t) :
    adjacentVariation (ts.flatMap LengthTriple.children) + ε * firstParent ts ≤
      adjacentVariation (ts.map LengthTriple.parent) / 3 +
        8 * ε * (ts.map LengthTriple.parent).sum := by
  induction ts with
  | nil => simp [adjacentVariation, firstParent]
  | cons t ts ih =>
    have ht := hvalid t (by simp)
    have htint := internal_variation_le ht
    have ih' := ih (fun s hs => hvalid s (by simp [hs]))
    cases ts with
    | nil =>
      have hmul := mul_nonneg hε ht.1
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, LengthTriple.children,
        adjacentVariation, firstParent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      linarith
    | cons s ts =>
      have hs := hvalid s (by simp)
      have hj := junction_variation_le ht hs
      simp only [List.flatMap_cons, LengthTriple.children, List.cons_append,
        List.nil_append, adjacentVariation, firstParent, List.map_cons, List.sum_cons] at ih' ⊢
      linarith

theorem refined_variation_le (ε : ℚ) (hε : 0 ≤ ε) (ts : List LengthTriple)
    (hvalid : ∀ t ∈ ts, ValidLengths ε t) :
    adjacentVariation (ts.flatMap LengthTriple.children) ≤
      adjacentVariation (ts.map LengthTriple.parent) / 3 +
        8 * ε * (ts.map LengthTriple.parent).sum := by
  have h := refined_variation_with_endpoint ε hε ts hvalid
  have hfirst : 0 ≤ firstParent ts := by
    cases ts with
    | nil => rfl
    | cons t ts => exact (hvalid t (by simp)).1
  have hmul := mul_nonneg hε hfirst
  linarith

def childrenList (p cuts : Interval) : List Interval :=
  [(p.1, cuts.1), (cuts.1, cuts.2), (cuts.2, p.2)]

noncomputable def orderedIntervals : ℕ → List Interval
  | 0 => [(1, 2)]
  | r + 1 => (orderedIntervals r).flatMap fun p => childrenList p ((Mesh.sequence r).nextCuts p)

theorem flatMap_toFinset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (xs : List α) (f : α → List β) :
    (xs.flatMap f).toFinset = xs.toFinset.biUnion (fun x => (f x).toFinset) := by
  ext y
  simp only [List.mem_toFinset, List.mem_flatMap, Finset.mem_biUnion]

theorem orderedIntervals_toFinset (r : ℕ) : (orderedIntervals r).toFinset = (Mesh.sequence r).leaves := by
  induction r with
  | zero => simp [orderedIntervals, Mesh.sequence, Mesh.initial]
  | succ r ih =>
    rw [orderedIntervals, flatMap_toFinset, ih]
    change _ = (Mesh.sequence r).next.leaves
    rw [Mesh.next_leaves]
    apply Finset.biUnion_congr rfl
    intro p hp
    simp [childrenList, children]

theorem orderedIntervals_length (r : ℕ) : (orderedIntervals r).length = 3 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [orderedIntervals, List.length_flatMap, childrenList, ih, pow_succ, Nat.mul_comm]

noncomputable def widths (r : ℕ) : List ℚ :=
  (orderedIntervals r).map (fun p => p.2 - p.1)

theorem widths_nonneg (r : ℕ) : ∀ x ∈ widths r, 0 ≤ x := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  have hpmem : p ∈ (Mesh.sequence r).leaves := by
    rw [← orderedIntervals_toFinset]
    exact List.mem_toFinset.mpr hp
  have hpos := ((Mesh.sequence r).bounds p hpmem).2.1
  linarith

theorem widths_sum_le_two (r : ℕ) : (widths r).sum ≤ 2 := by
  have hsum := List.sum_le_length_nsmul (widths r) (2 / (3 : ℚ) ^ r) (by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hpmem : p ∈ (Mesh.sequence r).leaves := by
      rw [← orderedIntervals_toFinset]
      exact List.mem_toFinset.mpr hp
    exact (Mesh.sequence_leaf_lengths r hpmem).2)
  simp only [widths, List.length_map, orderedIntervals_length, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat] at hsum
  have hcancel : (3 : ℚ) ^ r * (2 / (3 : ℚ) ^ r) = 2 := by field_simp
  rwa [hcancel] at hsum

theorem widths_max_bound (r : ℕ) : maxLength (widths r) ≤ 2 / (3 : ℚ) ^ r := by
  apply maxLength_le (by positivity)
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  have hpmem : p ∈ (Mesh.sequence r).leaves := by
    rw [← orderedIntervals_toFinset]
    exact List.mem_toFinset.mpr hp
  exact (Mesh.sequence_leaf_lengths r hpmem).2

noncomputable def actualTriple (r : ℕ) (p : Interval) : LengthTriple :=
  let cuts := (Mesh.sequence r).nextCuts p
  ⟨p.2 - p.1, cuts.1 - p.1, cuts.2 - cuts.1, p.2 - cuts.2⟩

theorem actualTriple_valid (r : ℕ) {p : Interval} (hp : p ∈ orderedIntervals r) :
    ValidLengths (roundError (r + 1)) (actualTriple r p) := by
  have hpmem : p ∈ (Mesh.sequence r).leaves := by
    rw [← orderedIntervals_toFinset]
    exact List.mem_toFinset.mpr hp
  have hc := (Mesh.sequence r).nextCuts_valid p hpmem
  have ha := abs_le.mp hc.2.2.2.1
  have hb := abs_le.mp hc.2.2.2.2
  have hlen := ((Mesh.sequence r).bounds p hpmem).2.1
  dsimp [ValidLengths, actualTriple]
  refine ⟨by linarith, ?_, ?_, ?_⟩ <;> apply abs_le.mpr <;> constructor <;> linarith

theorem widths_refinement (r : ℕ) :
    ((orderedIntervals r).map (actualTriple r)).flatMap LengthTriple.children = widths (r + 1) := by
  rw [widths, orderedIntervals, List.flatMap_map, List.map_flatMap]
  apply congrArg (fun f => (orderedIntervals r).flatMap f)
  funext p
  simp [actualTriple, LengthTriple.children, childrenList]

theorem widths_variation_step (r : ℕ) :
    adjacentVariation (widths (r + 1)) ≤ adjacentVariation (widths r) / 3 + 16 * roundError (r + 1) := by
  have h := refined_variation_le (roundError (r + 1)) (roundError_pos _).le
    ((orderedIntervals r).map (actualTriple r)) (by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      exact actualTriple_valid r hp)
  have hparents : ((orderedIntervals r).map (actualTriple r)).map LengthTriple.parent = widths r := by
    simp only [List.map_map]
    rfl
  rw [widths_refinement, hparents] at h
  have hsum := widths_sum_le_two r
  have he := roundError_pos (r + 1)
  nlinarith

def variationBudget (r : ℕ) : ℚ := 1 / (128 * (3 : ℚ) ^ r) - 1 / (128 * (9 : ℚ) ^ r)

theorem variationBudget_step (r : ℕ) :
    variationBudget (r + 1) = variationBudget r / 3 + 16 * roundError (r + 1) := by
  dsimp [variationBudget, roundError]
  rw [pow_mul]
  norm_num
  simp only [pow_succ]
  field_simp
  ring

theorem widths_variation_le_budget (r : ℕ) : adjacentVariation (widths r) ≤ variationBudget r := by
  induction r with
  | zero => simp [widths, orderedIntervals, adjacentVariation, variationBudget]
  | succ r ih =>
    have hstep := widths_variation_step r
    rw [variationBudget_step]
    linarith

theorem widths_variation_bound (r : ℕ) :
    adjacentVariation (widths r) ≤ 1 / (128 * (3 : ℚ) ^ r) := by
  have h := widths_variation_le_budget r
  have htail : (0 : ℚ) ≤ 1 / (128 * (9 : ℚ) ^ r) := by positivity
  dsimp [variationBudget] at h
  linarith

theorem childrenList_chain (ps : List Interval) (cuts : Interval → Interval)
    (hchain : ps.IsChain (fun p q => p.2 = q.1)) :
    (ps.flatMap (fun p => childrenList p (cuts p))).IsChain (fun p q => p.2 = q.1) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    cases ps with
    | nil => simp [childrenList, List.isChain_cons_cons]
    | cons q ps =>
      have hpq := (List.isChain_cons_cons.mp hchain).1
      have htail := ih (List.isChain_cons_cons.mp hchain).2
      simpa only [List.flatMap_cons, childrenList, List.cons_append, List.nil_append,
        List.isChain_cons_cons, hpq, true_and] using htail

theorem orderedIntervals_chain (r : ℕ) : (orderedIntervals r).IsChain (fun p q => p.2 = q.1) := by
  induction r with
  | zero => simp [orderedIntervals]
  | succ r ih => exact childrenList_chain _ _ ih

theorem ordered_lefts_pairwise (r : ℕ) :
    ((orderedIntervals r).map Prod.fst).Pairwise (· < ·) := by
  have hchain := (orderedIntervals_chain r).imp_of_mem_imp (S := fun p q => p.1 < q.1) (by
    intro p q hp hq hpq
    have hpmem : p ∈ (Mesh.sequence r).leaves := by
      rw [← orderedIntervals_toFinset]
      exact List.mem_toFinset.mpr hp
    have hpos := ((Mesh.sequence r).bounds p hpmem).2.1
    linarith)
  exact List.isChain_iff_pairwise.mp ((List.isChain_map Prod.fst).mpr hchain)

theorem ordered_lefts_eq_sort (r : ℕ) :
    (orderedIntervals r).map Prod.fst = (Mesh.sequence r).phases.sort (· ≤ ·) := by
  have hpair := ordered_lefts_pairwise r
  have hset : ((orderedIntervals r).map Prod.fst).toFinset = (Mesh.sequence r).phases := by
    change _ = (Mesh.sequence r).leaves.image Prod.fst
    rw [← orderedIntervals_toFinset]
    ext x
    simp
  have hsort := (List.toFinset_sort (r := (· ≤ ·)) hpair.nodup).mpr
    (hpair.imp (fun h => le_of_lt h))
  rw [hset] at hsort
  exact hsort.symm

theorem parentPrefix_eq_take (r n : ℕ) :
    (Mesh.sequence r).parentPrefix n = ((orderedIntervals r).take n).toFinset := by
  let M := Mesh.sequence r
  have hinj := left_endpoint_inj M.separated (fun p hp => (M.bounds p hp).2.1)
  have hsort := (ordered_lefts_eq_sort r).symm
  ext p
  constructor
  · intro hp
    obtain ⟨hpM, hleft⟩ := Finset.mem_filter.mp hp
    change p.1 ∈ ((M.phases.sort (· ≤ ·)).take n).toFinset at hleft
    rw [hsort, ← List.map_take] at hleft
    obtain ⟨q, hq, hqp⟩ := List.mem_map.mp (List.mem_toFinset.mp hleft)
    have hqM : q ∈ M.leaves := by
      rw [← orderedIntervals_toFinset]
      exact List.mem_toFinset.mpr (List.take_subset _ _ hq)
    have heq := hinj hqM hpM hqp
    exact heq ▸ List.mem_toFinset.mpr hq
  · intro hp
    have hp' := List.mem_toFinset.mp hp
    have hpM : p ∈ M.leaves := by
      rw [← orderedIntervals_toFinset]
      exact List.mem_toFinset.mpr (List.take_subset _ _ hp')
    apply Finset.mem_filter.mpr
    refine ⟨hpM, ?_⟩
    change p.1 ∈ ((M.phases.sort (· ≤ ·)).take n).toFinset
    rw [hsort, ← List.map_take]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp', rfl⟩)

noncomputable def refinedPrefixWidths (r n : ℕ) : List ℚ :=
  (((orderedIntervals r).take n).flatMap fun p => childrenList p ((Mesh.sequence r).nextCuts p)).map
    (fun p => p.2 - p.1)

noncomputable def coarseSuffixWidths (r n : ℕ) : List ℚ :=
  ((orderedIntervals r).drop n).map (fun p => p.2 - p.1)

noncomputable def partialWidths (r n : ℕ) : List ℚ :=
  refinedPrefixWidths r n ++ coarseSuffixWidths r n

theorem refinedPrefixWidths_append (r n : ℕ) :
    widths (r + 1) = refinedPrefixWidths r n ++
      ((((orderedIntervals r).drop n).flatMap fun p => childrenList p ((Mesh.sequence r).nextCuts p)).map
        (fun p => p.2 - p.1)) := by
  have h := congrArg (fun ps : List Interval =>
    (ps.flatMap (fun p => childrenList p ((Mesh.sequence r).nextCuts p))).map (fun p => p.2 - p.1))
    (List.take_append_drop n (orderedIntervals r))
  simpa only [List.flatMap_append, List.map_append, widths, orderedIntervals,
    refinedPrefixWidths] using h.symm

theorem coarseSuffixWidths_append (r n : ℕ) :
    widths r = (((orderedIntervals r).take n).map (fun p => p.2 - p.1)) ++ coarseSuffixWidths r n := by
  have h := congrArg (List.map (fun p : Interval => p.2 - p.1))
    (List.take_append_drop n (orderedIntervals r))
  simpa only [List.map_append, widths, coarseSuffixWidths] using h.symm

theorem partialWidths_nonneg (r n : ℕ) : ∀ x ∈ partialWidths r n, 0 ≤ x := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · apply widths_nonneg (r + 1) x
    rw [refinedPrefixWidths_append r n]
    exact List.mem_append_left _ hx
  · apply widths_nonneg r x
    rw [coarseSuffixWidths_append r n]
    exact List.mem_append_right _ hx

theorem partialWidths_variation_bound (r n : ℕ) :
    adjacentVariation (partialWidths r n) ≤ 3 / (3 : ℚ) ^ r := by
  have href := refinedPrefixWidths_append r n
  have hcoarse := coarseSuffixWidths_append r n
  have hvref := adjacentVariation_append_le (refinedPrefixWidths r n)
    ((((orderedIntervals r).drop n).flatMap fun p => childrenList p ((Mesh.sequence r).nextCuts p)).map
      (fun p => p.2 - p.1))
  rw [← href] at hvref
  have hvold := adjacentVariation_append_right_le
    (((orderedIntervals r).take n).map (fun p => p.2 - p.1)) (coarseSuffixWidths r n)
  rw [← hcoarse] at hvold
  have hmref := maxLength_append_le (refinedPrefixWidths r n)
    ((((orderedIntervals r).drop n).flatMap fun p => childrenList p ((Mesh.sequence r).nextCuts p)).map
      (fun p => p.2 - p.1))
  rw [← href] at hmref
  have hmold := maxLength_append_right_le
    (((orderedIntervals r).take n).map (fun p => p.2 - p.1)) (coarseSuffixWidths r n)
  rw [← hcoarse] at hmold
  have happ := adjacentVariation_append_bound (refinedPrefixWidths r n) (coarseSuffixWidths r n)
    (fun x hx => partialWidths_nonneg r n x (List.mem_append_left _ hx))
    (fun x hx => partialWidths_nonneg r n x (List.mem_append_right _ hx))
  have hv0 := widths_variation_bound r
  have hv1 := widths_variation_bound (r + 1)
  have hm0 := widths_max_bound r
  have hm1 := widths_max_bound (r + 1)
  rw [pow_succ] at hv1 hm1
  have hp : (0 : ℚ) < 3 ^ r := by positivity
  change adjacentVariation (refinedPrefixWidths r n ++ coarseSuffixWidths r n) ≤ _
  have hbounds : 1 / (128 * ((3 : ℚ) ^ r * 3)) + 1 / (128 * (3 : ℚ) ^ r) +
      2 / ((3 : ℚ) ^ r * 3) + 2 / (3 : ℚ) ^ r ≤ 3 / (3 : ℚ) ^ r := by
    field_simp
    nlinarith
  linarith

theorem partialWidths_max_bound (r n : ℕ) : maxLength (partialWidths r n) ≤ 2 / (3 : ℚ) ^ r := by
  rw [partialWidths, maxLength_append]
  apply max_le
  · have h := maxLength_append_le (refinedPrefixWidths r n)
      ((((orderedIntervals r).drop n).flatMap fun p => childrenList p ((Mesh.sequence r).nextCuts p)).map
        (fun p => p.2 - p.1))
    rw [← refinedPrefixWidths_append] at h
    have hm := widths_max_bound (r + 1)
    have hp : (3 : ℚ) ^ r ≤ 3 ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (h.trans hm).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hp)
  · have h := maxLength_append_right_le
      (((orderedIntervals r).take n).map (fun p => p.2 - p.1)) (coarseSuffixWidths r n)
    rw [← coarseSuffixWidths_append] at h
    exact h.trans (widths_max_bound r)

theorem partialWidths_prefix_bound (r n k : ℕ) :
    |alternatingSum ((partialWidths r n).take k)| ≤ 5 / (3 : ℚ) ^ r := by
  have h := abs_alternatingPrefix_le (partialWidths r n) (partialWidths_nonneg r n) k
  have hv := partialWidths_variation_bound r n
  have hm := partialWidths_max_bound r n
  have hsum : 3 / (3 : ℚ) ^ r + 2 / (3 : ℚ) ^ r = 5 / (3 : ℚ) ^ r := by ring
  linarith

noncomputable def partialIntervals (r n : ℕ) : List Interval :=
  ((orderedIntervals r).take n).flatMap (fun p => childrenList p ((Mesh.sequence r).nextCuts p)) ++
    (orderedIntervals r).drop n

theorem partialIntervals_widths (r n : ℕ) :
    (partialIntervals r n).map (fun p => p.2 - p.1) = partialWidths r n := by
  rw [partialIntervals, List.map_append]
  rfl

theorem refine_prefix_chain (ps qs : List Interval) (cuts : Interval → Interval)
    (hchain : (ps ++ qs).IsChain (fun p q => p.2 = q.1)) :
    (ps.flatMap (fun p => childrenList p (cuts p)) ++ qs).IsChain (fun p q => p.2 = q.1) := by
  induction ps with
  | nil => exact hchain
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases qs with
      | nil => simp [childrenList, List.isChain_cons_cons]
      | cons q qs =>
        have hpq := (List.isChain_cons_cons.mp hchain).1
        have htail := (List.isChain_cons_cons.mp hchain).2
        simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, childrenList,
          List.cons_append, List.nil_append, List.isChain_cons_cons, hpq, true_and] using htail
    | cons q ps =>
      have hpq := (List.isChain_cons_cons.mp hchain).1
      have htail := ih (List.isChain_cons_cons.mp hchain).2
      simpa only [List.flatMap_cons, childrenList, List.cons_append, List.nil_append,
        List.isChain_cons_cons, hpq, true_and] using htail

theorem partialIntervals_chain (r n : ℕ) :
    (partialIntervals r n).IsChain (fun p q => p.2 = q.1) := by
  apply refine_prefix_chain
  simpa only [List.take_append_drop] using orderedIntervals_chain r

theorem partialIntervals_phases (r n : ℕ) :
    (partialIntervals r n).toFinset.image Prod.fst =
      (Mesh.sequence r).partialPhases ((Mesh.sequence r).parentPrefix n) := by
  let M := Mesh.sequence r
  let P := ((orderedIntervals r).take n).toFinset
  let S := ((orderedIntervals r).drop n).toFinset
  have hparentUnion : P ∪ S = M.leaves := by
    rw [← List.toFinset_append, List.take_append_drop, orderedIntervals_toFinset]
  have hprefix : M.parentPrefix n = P := parentPrefix_eq_take r n
  have hchild : (((orderedIntervals r).take n).flatMap
      (fun p => childrenList p (M.nextCuts p))).toFinset = refinedLeaves P M.nextCuts := by
    rw [flatMap_toFinset]
    apply Finset.biUnion_congr rfl
    intro p hp
    simp [childrenList, children]
  rw [partialIntervals, List.toFinset_append, hchild, Finset.image_union, refined_left_endpoints]
  change (P.image Prod.fst ∪ P.biUnion (fun p => {(M.nextCuts p).1, (M.nextCuts p).2})) ∪
    S.image Prod.fst = _
  rw [Finset.union_right_comm, ← Finset.image_union, hparentUnion, hprefix]
  rfl

theorem partialIntervals_positive (r n : ℕ) : ∀ p ∈ partialIntervals r n, p.1 < p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
    have hqM : q ∈ (Mesh.sequence r).leaves := by
      rw [← orderedIntervals_toFinset]
      exact List.mem_toFinset.mpr (List.take_subset _ _ hq)
    have hchild : p ∈ children q ((Mesh.sequence r).nextCuts q) := by
      simpa [childrenList, children] using List.mem_toFinset.mpr hp
    exact (children_inside ((Mesh.sequence r).nextCuts_valid q hqM) hchild).2.1
  · have hpM : p ∈ (Mesh.sequence r).leaves := by
      rw [← orderedIntervals_toFinset]
      exact List.mem_toFinset.mpr (List.drop_subset _ _ hp)
    exact ((Mesh.sequence r).bounds p hpM).2.1

theorem partialIntervals_lefts_pairwise (r n : ℕ) :
    ((partialIntervals r n).map Prod.fst).Pairwise (· < ·) := by
  have hchain := (partialIntervals_chain r n).imp_of_mem_imp (S := fun p q => p.1 < q.1) (by
    intro p q hp hq hpq
    have hpos := partialIntervals_positive r n p hp
    linarith)
  exact List.isChain_iff_pairwise.mp ((List.isChain_map Prod.fst).mpr hchain)

theorem partialIntervals_lefts_eq_sort (r n : ℕ) :
    (partialIntervals r n).map Prod.fst =
      ((Mesh.sequence r).partialPhases ((Mesh.sequence r).parentPrefix n)).sort (· ≤ ·) := by
  have hpair := partialIntervals_lefts_pairwise r n
  have hset : ((partialIntervals r n).map Prod.fst).toFinset =
      (Mesh.sequence r).partialPhases ((Mesh.sequence r).parentPrefix n) := by
    rw [← partialIntervals_phases]
    ext x
    simp
  have hsort := (List.toFinset_sort (r := (· ≤ ·)) hpair.nodup).mpr
    (hpair.imp (fun h => le_of_lt h))
  rw [hset] at hsort
  exact hsort.symm

namespace Cursor

noncomputable def widths (C : Cursor) : List ℚ := partialWidths C.round C.offset

theorem widths_variation_bound (C : Cursor) :
    adjacentVariation C.widths ≤ 9 / (C.phases.card : ℚ) := by
  have hbound := partialWidths_variation_bound C.round C.offset
  have hm : C.phases.card ≤ 3 ^ (C.round + 1) := by
    rw [C.phases_card, pow_succ]
    have := C.bound
    omega
  have hm0 : (0 : ℚ) < C.phases.card := by
    have hcard := C.phases_card
    have hpow : 0 < (3 : ℕ) ^ C.round := by positivity
    exact_mod_cast (by omega : 0 < C.phases.card)
  have hm' : (C.phases.card : ℚ) ≤ (3 : ℚ) ^ C.round * 3 := by
    exact_mod_cast (by simpa only [pow_succ] using hm)
  have hratio : 3 / (3 : ℚ) ^ C.round ≤ 9 / (C.phases.card : ℚ) := by
    apply (div_le_div_iff₀ (by positivity : (0 : ℚ) < 3 ^ C.round) hm0).mpr
    linarith
  exact hbound.trans hratio

theorem widths_max_bound (C : Cursor) : maxLength C.widths ≤ 6 / (C.phases.card : ℚ) := by
  have hbound := partialWidths_max_bound C.round C.offset
  have hm : C.phases.card ≤ 3 ^ (C.round + 1) := by
    rw [C.phases_card, pow_succ]
    have := C.bound
    omega
  have hm0 : (0 : ℚ) < C.phases.card := by
    have hcard := C.phases_card
    have hpow : 0 < (3 : ℕ) ^ C.round := by positivity
    exact_mod_cast (by omega : 0 < C.phases.card)
  have hm' : (C.phases.card : ℚ) ≤ (3 : ℚ) ^ C.round * 3 := by
    exact_mod_cast (by simpa only [pow_succ] using hm)
  have hratio : 2 / (3 : ℚ) ^ C.round ≤ 6 / (C.phases.card : ℚ) := by
    apply (div_le_div_iff₀ (by positivity : (0 : ℚ) < 3 ^ C.round) hm0).mpr
    linarith
  exact hbound.trans hratio

theorem alternatingPrefix_bound (C : Cursor) (k : ℕ) :
    |alternatingSum (C.widths.take k)| ≤ 15 / (C.phases.card : ℚ) := by
  have h := abs_alternatingPrefix_le C.widths (partialWidths_nonneg C.round C.offset) k
  have hv := C.widths_variation_bound
  have hm := C.widths_max_bound
  have hsum : 9 / (C.phases.card : ℚ) + 6 / (C.phases.card : ℚ) =
      15 / (C.phases.card : ℚ) := by ring
  linarith

theorem partial_alternatingPrefix_bound (C : Cursor) (k : ℕ) {t : ℚ}
    (ht : |t| ≤ maxLength C.widths) :
    |alternatingSum (C.widths.take k) + (-1 : ℚ) ^ k * t| ≤ 21 / (C.phases.card : ℚ) := by
  have h := abs_partial_alternatingPrefix_le C.widths (partialWidths_nonneg C.round C.offset) k ht
  have hv := C.widths_variation_bound
  have hm := C.widths_max_bound
  have hsum : 9 / (C.phases.card : ℚ) + 2 * (6 / (C.phases.card : ℚ)) =
      21 / (C.phases.card : ℚ) := by ring
  linarith

end Cursor

end Erdos197Density.PhaseGrid

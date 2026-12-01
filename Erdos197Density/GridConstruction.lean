import Erdos197Density.PhaseGrid
import Erdos197Density.Construction

namespace Erdos197Density.PhaseGrid

abbrev Interval := ℚ × ℚ

/-- The two new boundaries of a near-trisection of a parent interval. -/
def CutsIn (r : ℕ) (parent cuts : Interval) : Prop :=
  parent.1 < cuts.1 ∧ cuts.1 < cuts.2 ∧ cuts.2 < parent.2 ∧
    |cuts.1 - (parent.1 + (parent.2 - parent.1) / 3)| ≤
      roundError r * (parent.2 - parent.1) ∧
    |cuts.2 - (parent.2 - (parent.2 - parent.1) / 3)| ≤
      roundError r * (parent.2 - parent.1)

def selectedPhases (A : Finset ℚ) (parents : Finset Interval) (cuts : Interval → Interval) :
    Finset ℚ :=
  A ∪ parents.biUnion (fun p => { (cuts p).1, (cuts p).2 })

/-- A finite round chooses every parent's cuts successively on the same denominator. -/
theorem exists_round_refinement (parents : Finset Interval) (r : ℕ)
    (hdisjoint : (parents : Set Interval).Pairwise (fun p q => p.2 ≤ q.1 ∨ q.2 ≤ p.1))
    (hparents : ∀ p ∈ parents, 1 ≤ p.1 ∧ p.2 ≤ 2 ∧ p.1 < p.2 ∧
      1 / (2 * (3 : ℚ) ^ r) ≤ p.2 - p.1)
    {A : Finset ℚ} (hAph : DyadicPhases A (roundExponent r)) (hA : APFree A)
    (hbudget : A.card + 2 * parents.card ≤ 3 ^ r)
    (hleaf : ∀ p ∈ parents, ∀ a ∈ A, ¬ (p.1 < a ∧ a < p.2)) :
    ∃ cuts : Interval → Interval,
      (∀ p ∈ parents, CutsIn r p (cuts p)) ∧
      APFree (selectedPhases A parents cuts) ∧
      DyadicPhases (selectedPhases A parents cuts) (roundExponent r) ∧
      (selectedPhases A parents cuts).card = A.card + 2 * parents.card := by
  induction parents using Finset.induction_on generalizing A with
  | empty =>
    refine ⟨fun _ => (0, 0), ?_, ?_, ?_, ?_⟩
    · simp
    · simpa [selectedPhases] using hA
    · simpa [selectedPhases] using hAph
    · simp [selectedPhases]
  | @insert p parents hp ih =>
    have hpcard : (insert p parents).card = parents.card + 1 := Finset.card_insert_of_notMem hp
    obtain ⟨hup, hvp, huv, hTp⟩ := hparents p (Finset.mem_insert_self _ _)
    obtain ⟨a, c, hua, hac, hcv, ha, hc, hAf, hAph', hAcard⟩ :=
      exists_round_split r hAph hA (by rw [hpcard] at hbudget; omega)
        hup hvp huv hTp (hleaf p (Finset.mem_insert_self _ _))
    let A' := insert c (insert a A)
    have hdisjoint' : (parents : Set Interval).Pairwise (fun p q => p.2 ≤ q.1 ∨ q.2 ≤ p.1) :=
      hdisjoint.mono (Finset.subset_insert _ _)
    have hparents' := fun q hq => hparents q (Finset.mem_insert_of_mem hq)
    have hbudget' : A'.card + 2 * parents.card ≤ 3 ^ r := by
      dsimp [A']
      rw [hAcard]
      rw [hpcard] at hbudget
      omega
    have hleaf' : ∀ q ∈ parents, ∀ x ∈ A', ¬ (q.1 < x ∧ x < q.2) := by
      intro q hq x hx hinside
      have hqp : q ≠ p := by intro h; exact hp (h ▸ hq)
      have hsep : p.2 ≤ q.1 ∨ q.2 ≤ p.1 :=
        hdisjoint (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hq) hqp.symm
      rcases Finset.mem_insert.mp hx with hx | hx
      · subst x
        rcases hsep with hsep | hsep <;> linarith [hinside.1, hinside.2]
      · rcases Finset.mem_insert.mp hx with hx | hx
        · subst x
          rcases hsep with hsep | hsep <;> linarith [hinside.1, hinside.2]
        · exact hleaf q (Finset.mem_insert_of_mem hq) x hx hinside
    obtain ⟨rest, hrest, hfree, hph, hcard⟩ :=
      ih hdisjoint' hparents' hAph' hAf hbudget' hleaf'
    let cuts : Interval → Interval := fun q => if q = p then (a, c) else rest q
    have hcutsP : cuts p = (a, c) := by simp [cuts]
    have hcutsRest : parents.biUnion (fun q => {(cuts q).1, (cuts q).2}) =
        parents.biUnion (fun q => {(rest q).1, (rest q).2}) := by
      apply Finset.biUnion_congr rfl
      intro q hq
      have hqp : q ≠ p := by intro h; exact hp (h ▸ hq)
      simp [cuts, hqp]
    have hselected : selectedPhases A (insert p parents) cuts = selectedPhases A' parents rest := by
      rw [selectedPhases, Finset.biUnion_insert, hcutsP, hcutsRest, selectedPhases]
      ext x
      simp only [A', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    refine ⟨cuts, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with hq | hq
      · subst q
        rw [hcutsP]
        exact ⟨hua, hac, hcv, ha, hc⟩
      · have hqp : q ≠ p := by intro h; exact hp (h ▸ hq)
        simpa [cuts, hqp] using hrest q hq
    · rw [hselected]
      exact hfree
    · rw [hselected]
      exact hph
    · rw [hselected, hcard, hpcard]
      rw [hAcard]
      omega

def children (p cuts : Interval) : Finset Interval :=
  {(p.1, cuts.1), (cuts.1, cuts.2), (cuts.2, p.2)}

def refinedLeaves (parents : Finset Interval) (cuts : Interval → Interval) : Finset Interval :=
  parents.biUnion (fun p => children p (cuts p))

theorem children_inside {r : ℕ} {p cuts q : Interval} (hc : CutsIn r p cuts)
    (hq : q ∈ children p cuts) :
    p.1 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ p.2 := by
  simp only [children, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> dsimp at * <;>
    exact ⟨by linarith [hc.1, hc.2.1, hc.2.2.1], by linarith [hc.1, hc.2.1, hc.2.2.1],
      by linarith [hc.2.1, hc.2.2.1]⟩

theorem children_pairwise {r : ℕ} {p cuts : Interval} (hc : CutsIn r p cuts) :
    (children p cuts : Set Interval).Pairwise (fun p q => p.2 ≤ q.1 ∨ q.2 ≤ p.1) := by
  intro q hq t ht hqt
  change q ∈ children p cuts at hq
  change t ∈ children p cuts at ht
  simp only [children, Finset.mem_insert, Finset.mem_singleton] at hq ht
  rcases hq with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
    dsimp at * <;> first
    | exact False.elim (hqt rfl)
    | left; linarith [hc.1, hc.2.1, hc.2.2.1]
    | right; linarith [hc.1, hc.2.1, hc.2.2.1]

theorem left_endpoint_inj {leaves : Finset Interval}
    (hsep : (leaves : Set Interval).Pairwise (fun p q => p.2 ≤ q.1 ∨ q.2 ≤ p.1))
    (hpos : ∀ p ∈ leaves, p.1 < p.2) :
    Set.InjOn Prod.fst (leaves : Set Interval) := by
  intro p hp q hq hpq
  by_contra hne
  have hpp := hpos p hp
  have hqq := hpos q hq
  rcases hsep hp hq hne with hs | hs <;> linarith

theorem refined_left_endpoints (parents : Finset Interval) (cuts : Interval → Interval) :
    (refinedLeaves parents cuts).image Prod.fst = selectedPhases (parents.image Prod.fst) parents cuts := by
  rw [refinedLeaves, Finset.biUnion_image]
  simp only [children, Finset.image_insert, Finset.image_singleton]
  ext x
  simp only [selectedPhases, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_union, Finset.mem_image, Prod.exists]
  aesop

theorem refined_separated {parents : Finset Interval} {cuts : Interval → Interval} {r : ℕ}
    (hsep : (parents : Set Interval).Pairwise (fun p q => p.2 ≤ q.1 ∨ q.2 ≤ p.1))
    (hcuts : ∀ p ∈ parents, CutsIn r p (cuts p)) :
    (refinedLeaves parents cuts : Set Interval).Pairwise
      (fun p q => p.2 ≤ q.1 ∨ q.2 ≤ p.1) := by
  intro u hu v hv huv
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
  by_cases hpq : p = q
  · subst q
    exact children_pairwise (hcuts p hp) hu hv huv
  · have hub := children_inside (hcuts p hp) hu
    have hvb := children_inside (hcuts q hq) hv
    rcases hsep hp hq hpq with hs | hs
    · exact Or.inl (hub.2.2.trans (hs.trans hvb.1))
    · exact Or.inr (hvb.2.2.trans (hs.trans hub.1))

theorem refined_bounds {parents : Finset Interval} {cuts : Interval → Interval} {r : ℕ}
    (hparent : ∀ p ∈ parents, (1 : ℚ) ≤ p.1 ∧ p.2 ≤ 2)
    (hcuts : ∀ p ∈ parents, CutsIn r p (cuts p)) :
    ∀ q ∈ refinedLeaves parents cuts, 1 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 2 := by
  intro q hq
  obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.mp hq
  have hb := children_inside (hcuts p hp) hq
  exact ⟨(hparent p hp).1.trans hb.1, hb.2.1, hb.2.2.trans (hparent p hp).2⟩

theorem refined_cover {parents : Finset Interval} {cuts : Interval → Interval}
    (hcover : ∀ x : ℚ, 1 ≤ x → x < 2 → ∃ p ∈ parents, p.1 ≤ x ∧ x < p.2) :
    ∀ x : ℚ, 1 ≤ x → x < 2 → ∃ q ∈ refinedLeaves parents cuts, q.1 ≤ x ∧ x < q.2 := by
  intro x hx1 hx2
  obtain ⟨p, hp, hpx, hxp⟩ := hcover x hx1 hx2
  by_cases hxa : x < (cuts p).1
  · refine ⟨(p.1, (cuts p).1), Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩, hpx, hxa⟩
    simp [children]
  · by_cases hxc : x < (cuts p).2
    · refine ⟨((cuts p).1, (cuts p).2), Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩,
        le_of_not_gt hxa, hxc⟩
      simp [children]
    · refine ⟨((cuts p).2, p.2), Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩,
        le_of_not_gt hxc, hxp⟩
      simp [children]

theorem children_length_bounds {r : ℕ} {p cuts q : Interval} (hc : CutsIn r p cuts)
    (hq : q ∈ children p cuts) :
    (1 / 3 - 2 * roundError r) * (p.2 - p.1) ≤ q.2 - q.1 ∧
      q.2 - q.1 ≤ (1 / 3 + 2 * roundError r) * (p.2 - p.1) := by
  have ha := abs_le.mp hc.2.2.2.1
  have hb := abs_le.mp hc.2.2.2.2
  have he := roundError_pos r
  have hlen : 0 < p.2 - p.1 := by linarith [hc.1, hc.2.1, hc.2.2.1]
  have hprod := mul_pos he hlen
  simp only [children, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> dsimp <;> constructor <;> nlinarith

/-- A complete round's partition of the phase interval. -/
structure Mesh (r : ℕ) where
  leaves : Finset Interval
  separated : (leaves : Set Interval).Pairwise (fun p q => p.2 ≤ q.1 ∨ q.2 ≤ p.1)
  bounds : ∀ p ∈ leaves, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 2
  cover : ∀ x : ℚ, 1 ≤ x → x < 2 → ∃ p ∈ leaves, p.1 ≤ x ∧ x < p.2
  cardinality : leaves.card = 3 ^ r
  lengths : ∀ p ∈ leaves,
    1 - lengthAllowance r ≤ (p.2 - p.1) * 3 ^ r ∧
      (p.2 - p.1) * 3 ^ r ≤ 1 + lengthAllowance r
  dyadic : DyadicPhases (leaves.image Prod.fst) (roundExponent r)
  free : APFree (leaves.image Prod.fst)

namespace Mesh

def phases {r : ℕ} (M : Mesh r) : Finset ℚ := M.leaves.image Prod.fst

theorem card_phases {r : ℕ} (M : Mesh r) : M.phases.card = 3 ^ r := by
  rw [phases, Finset.card_image_of_injOn]
  · exact M.cardinality
  · exact left_endpoint_inj M.separated (fun p hp => (M.bounds p hp).2.1)

theorem no_interior {r : ℕ} (M : Mesh r) :
    ∀ p ∈ M.leaves, ∀ a ∈ M.phases, ¬ (p.1 < a ∧ a < p.2) := by
  intro p hp a ha hinside
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
  by_cases hpq : p = q
  · subst q
    exact (lt_irrefl _ hinside.1)
  · rcases M.separated hp hq hpq with hs | hs
    · linarith [hinside.2]
    · have hqpos := (M.bounds q hq).2.1
      linarith [hinside.1]

def initial : Mesh 0 where
  leaves := {(1, 2)}
  separated := by simp
  bounds := by simp
  cover := by intro x hx hx'; exact ⟨(1, 2), by simp, hx, hx'⟩
  cardinality := by simp
  lengths := by norm_num [lengthAllowance]
  dyadic := by
    intro a ha
    simp only [Finset.image_singleton, Finset.mem_singleton] at ha
    subst a
    exact ⟨by norm_num, by norm_num, (2 : ℤ) ^ roundExponent 0, by norm_num⟩
  free := by simpa using singleton_apFree 1 (by norm_num)

theorem exists_next {r : ℕ} (M : Mesh r) :
    ∃ (cuts : Interval → Interval) (N : Mesh (r + 1)),
      (∀ p ∈ M.leaves, CutsIn (r + 1) p (cuts p)) ∧
      N.leaves = refinedLeaves M.leaves cuts := by
  have hph : DyadicPhases M.phases (roundExponent (r + 1)) :=
    dyadicPhases_mono M.dyadic (by dsimp [roundExponent]; omega)
  have hparents : ∀ p ∈ M.leaves, 1 ≤ p.1 ∧ p.2 ≤ 2 ∧ p.1 < p.2 ∧
      1 / (2 * (3 : ℚ) ^ (r + 1)) ≤ p.2 - p.1 := by
    intro p hp
    have hb := M.bounds p hp
    have hl := (normalized_bounds_imply_length_bounds r (M.lengths p hp)).1
    have hpow : (3 : ℚ) ^ r ≤ 3 ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    refine ⟨hb.1, hb.2.2, hb.2.1, ?_⟩
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hl
  have hbudget : M.phases.card + 2 * M.leaves.card ≤ 3 ^ (r + 1) := by
    rw [M.card_phases, M.cardinality, pow_succ]
    omega
  obtain ⟨cuts, hc, hfree, hdyadic, hcard⟩ := exists_round_refinement M.leaves (r + 1)
    M.separated hparents hph M.free hbudget M.no_interior
  have hsep := refined_separated M.separated hc
  have hb := refined_bounds (fun p hp => ⟨(M.bounds p hp).1, (M.bounds p hp).2.2⟩) hc
  have hphases : (refinedLeaves M.leaves cuts).image Prod.fst =
      selectedPhases M.phases M.leaves cuts := refined_left_endpoints M.leaves cuts
  have hnewcard : (refinedLeaves M.leaves cuts).card = 3 ^ (r + 1) := by
    have hinj := left_endpoint_inj hsep (fun p hp => (hb p hp).2.1)
    have himage := Finset.card_image_of_injOn hinj
    rw [hphases, hcard, M.card_phases, M.cardinality] at himage
    rw [pow_succ]
    omega
  let N : Mesh (r + 1) :=
    { leaves := refinedLeaves M.leaves cuts
      separated := hsep
      bounds := hb
      cover := refined_cover M.cover
      cardinality := hnewcard
      lengths := by
        intro q hq
        obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.mp hq
        exact normalized_child_bounds r (M.lengths p hp) (children_length_bounds (hc p hp) hq)
      dyadic := by
        rw [hphases]
        exact hdyadic
      free := by
        rw [hphases]
        exact hfree }
  exact ⟨cuts, N, hc, rfl⟩

noncomputable def nextCuts {r : ℕ} (M : Mesh r) : Interval → Interval :=
  Classical.choose M.exists_next

noncomputable def next {r : ℕ} (M : Mesh r) : Mesh (r + 1) :=
  Classical.choose (Classical.choose_spec M.exists_next)

theorem nextCuts_valid {r : ℕ} (M : Mesh r) :
    ∀ p ∈ M.leaves, CutsIn (r + 1) p (M.nextCuts p) :=
  (Classical.choose_spec (Classical.choose_spec M.exists_next)).1

theorem next_leaves {r : ℕ} (M : Mesh r) :
    M.next.leaves = refinedLeaves M.leaves M.nextCuts :=
  (Classical.choose_spec (Classical.choose_spec M.exists_next)).2

theorem next_phases {r : ℕ} (M : Mesh r) :
    M.next.phases = selectedPhases M.phases M.leaves M.nextCuts := by
  rw [phases, M.next_leaves]
  exact refined_left_endpoints M.leaves M.nextCuts

theorem phases_subset_next {r : ℕ} (M : Mesh r) : M.phases ⊆ M.next.phases := by
  rw [M.next_phases]
  exact Finset.subset_union_left

noncomputable def sequence : (r : ℕ) → Mesh r
  | 0 => initial
  | r + 1 => (sequence r).next

theorem sequence_phases_mono {r s : ℕ} (hrs : r ≤ s) :
    (sequence r).phases ⊆ (sequence s).phases := by
  induction s, hrs using Nat.le_induction with
  | base => rfl
  | succ s hrs ih => exact ih.trans (sequence s).phases_subset_next

theorem sequence_ray_free (r : ℕ) {x y z : ℚ}
    (hx : x ∈ rays (sequence r).phases) (hy : y ∈ rays (sequence r).phases)
    (hz : z ∈ rays (sequence r).phases) (hxy : x < y) (heq : x + z = 2 * y) : False :=
  rays_no_ap (sequence r).free (fun a ha =>
    ⟨((sequence r).dyadic a ha).1, ((sequence r).dyadic a ha).2.1⟩) hx hy hz hxy heq

theorem sequence_leaf_lengths (r : ℕ) {p : Interval} (hp : p ∈ (sequence r).leaves) :
    1 / (2 * (3 : ℚ) ^ r) ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ 2 / (3 : ℚ) ^ r :=
  normalized_bounds_imply_length_bounds r ((sequence r).lengths p hp)

noncomputable def partialPhases {r : ℕ} (M : Mesh r) (parents : Finset Interval) : Finset ℚ :=
  selectedPhases M.phases parents M.nextCuts

theorem partialPhases_subset_next {r : ℕ} (M : Mesh r) {parents : Finset Interval}
    (hparents : parents ⊆ M.leaves) : M.partialPhases parents ⊆ M.next.phases := by
  rw [M.next_phases]
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Finset.mem_union_left _ hx
  · obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hparents hp, hx⟩)

theorem partialPhases_free {r : ℕ} (M : Mesh r) {parents : Finset Interval}
    (hparents : parents ⊆ M.leaves) : APFree (M.partialPhases parents) := by
  have hsub := M.partialPhases_subset_next hparents
  intro i j hj a ha c hc d hd heq
  exact M.next.free i j hj a (hsub ha) c (hsub hc) d (hsub hd) heq

theorem partialPhases_dyadic {r : ℕ} (M : Mesh r) {parents : Finset Interval}
    (hparents : parents ⊆ M.leaves) :
    DyadicPhases (M.partialPhases parents) (roundExponent (r + 1)) := by
  intro a ha
  exact M.next.dyadic a (M.partialPhases_subset_next hparents ha)

theorem mem_cut_inside {r : ℕ} (M : Mesh r) {p : Interval} (hp : p ∈ M.leaves)
    {x : ℚ} (hx : x ∈ ({(M.nextCuts p).1, (M.nextCuts p).2} : Finset ℚ)) : p.1 < x ∧ x < p.2 := by
  have hc := M.nextCuts_valid p hp
  rcases Finset.mem_insert.mp hx with hx | hx
  · subst x
    exact ⟨hc.1, hc.2.1.trans hc.2.2.1⟩
  · have hx' := Finset.mem_singleton.mp hx
    subst x
    exact ⟨hc.1.trans hc.2.1, hc.2.2.1⟩

theorem partialPhases_card {r : ℕ} (M : Mesh r) {parents : Finset Interval}
    (hparents : parents ⊆ M.leaves) :
    (M.partialPhases parents).card = 3 ^ r + 2 * parents.card := by
  have hdisjoint : Disjoint M.phases
      (parents.biUnion (fun p => {(M.nextCuts p).1, (M.nextCuts p).2})) := by
    apply Finset.disjoint_left.mpr
    intro x hxA hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    exact M.no_interior p (hparents hp) x hxA (M.mem_cut_inside (hparents hp) hx)
  have hpairwise : (parents : Set Interval).PairwiseDisjoint
      (fun p => ({(M.nextCuts p).1, (M.nextCuts p).2} : Finset ℚ)) := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro x hxp hxq
    have hpi := M.mem_cut_inside (hparents hp) hxp
    have hqi := M.mem_cut_inside (hparents hq) hxq
    rcases M.separated (hparents hp) (hparents hq) hpq with hs | hs <;> linarith
  rw [partialPhases, selectedPhases, Finset.card_union_of_disjoint hdisjoint,
    Finset.card_biUnion hpairwise, M.card_phases]
  have hsum : ∑ p ∈ parents, ({(M.nextCuts p).1, (M.nextCuts p).2} : Finset ℚ).card =
      ∑ _p ∈ parents, 2 := by
    apply Finset.sum_congr rfl
    intro p hp
    have hne := ne_of_lt (M.nextCuts_valid p (hparents hp)).2.1
    simp [hne]
  rw [hsum]
  simp only [Finset.sum_const, smul_eq_mul]
  omega

def parentPrefix {r : ℕ} (M : Mesh r) (n : ℕ) : Finset Interval :=
  M.leaves.filter fun p => p.1 ∈ ((M.phases.sort (· ≤ ·)).take n).toFinset

theorem prefix_subset {r : ℕ} (M : Mesh r) (n : ℕ) : M.parentPrefix n ⊆ M.leaves :=
  Finset.filter_subset _ _

theorem prefix_left_endpoints {r : ℕ} (M : Mesh r) (n : ℕ) :
    (M.parentPrefix n).image Prod.fst = ((M.phases.sort (· ≤ ·)).take n).toFinset := by
  ext x
  constructor
  · rintro hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hp).2
  · intro hx
    have hx' : x ∈ M.phases := (Finset.mem_sort (· ≤ ·)).mp
      (List.take_subset _ _ (List.mem_toFinset.mp hx))
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx'
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hx⟩, rfl⟩

theorem prefix_card {r : ℕ} (M : Mesh r) (n : ℕ) : (M.parentPrefix n).card = min n (3 ^ r) := by
  have hinj := left_endpoint_inj M.separated (fun p hp => (M.bounds p hp).2.1)
  have hcard := Finset.card_image_of_injOn (hinj.mono (M.prefix_subset n))
  rw [M.prefix_left_endpoints, List.toFinset_card_of_nodup
    ((List.take_sublist _ _).nodup ((M.phases.sort_nodup (· ≤ ·)))),
    List.length_take, Finset.length_sort, M.card_phases] at hcard
  exact hcard.symm

theorem prefix_full {r : ℕ} (M : Mesh r) : M.parentPrefix (3 ^ r) = M.leaves := by
  apply Finset.eq_of_subset_of_card_le (M.prefix_subset _)
  rw [M.prefix_card, M.cardinality, min_self]

theorem prefix_zero {r : ℕ} (M : Mesh r) : M.parentPrefix 0 = ∅ := by
  simp [parentPrefix]

theorem exists_parentAt {r : ℕ} (M : Mesh r) (i : Fin (3 ^ r)) :
    ∃ p ∈ M.leaves, p.1 = (M.phases.sort (· ≤ ·))[i.val]'(by
      rw [Finset.length_sort, M.card_phases]
      exact i.isLt) := by
  have hi : i.val < (M.phases.sort (· ≤ ·)).length := by
    rw [Finset.length_sort, M.card_phases]
    exact i.isLt
  have hmem := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  exact Finset.mem_image.mp hmem

noncomputable def parentAt {r : ℕ} (M : Mesh r) (i : Fin (3 ^ r)) : Interval :=
  Classical.choose (M.exists_parentAt i)

theorem parentAt_mem {r : ℕ} (M : Mesh r) (i : Fin (3 ^ r)) : M.parentAt i ∈ M.leaves :=
  (Classical.choose_spec (M.exists_parentAt i)).1

theorem parentAt_left {r : ℕ} (M : Mesh r) (i : Fin (3 ^ r)) :
    (M.parentAt i).1 = (M.phases.sort (· ≤ ·))[i.val]'(by
      rw [Finset.length_sort, M.card_phases]
      exact i.isLt) := (Classical.choose_spec (M.exists_parentAt i)).2

theorem prefix_succ {r : ℕ} (M : Mesh r) (i : Fin (3 ^ r)) :
    M.parentPrefix (i.val + 1) = insert (M.parentAt i) (M.parentPrefix i.val) := by
  have hi : i.val < (M.phases.sort (· ≤ ·)).length := by
    rw [Finset.length_sort, M.card_phases]
    exact i.isLt
  have hleft := M.parentAt_left i
  have hinj := left_endpoint_inj M.separated (fun p hp => (M.bounds p hp).2.1)
  ext p
  simp only [parentPrefix, List.take_succ_eq_append_getElem hi, List.toFinset_append,
    List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_filter,
    Finset.mem_insert, Finset.notMem_empty, or_false]
  constructor
  · rintro ⟨hp, hold | hnew⟩
    · exact Or.inr ⟨hp, hold⟩
    · exact Or.inl (hinj hp (M.parentAt_mem i) (hnew.trans hleft.symm))
  · rintro (hp | ⟨hp, hold⟩)
    · subst p
      exact ⟨M.parentAt_mem i, Or.inr hleft⟩
    · exact ⟨hp, Or.inl hold⟩

theorem partialPhases_prefix_succ {r : ℕ} (M : Mesh r) (i : Fin (3 ^ r)) :
    M.partialPhases (M.parentPrefix (i.val + 1)) =
      insert (M.nextCuts (M.parentAt i)).2
        (insert (M.nextCuts (M.parentAt i)).1 (M.partialPhases (M.parentPrefix i.val))) := by
  rw [M.prefix_succ]
  ext x
  simp only [partialPhases, selectedPhases, Finset.biUnion_insert,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

end Mesh

/-- The next parent to split, proceeding left to right within each round. -/
structure Cursor where
  round : ℕ
  offset : ℕ
  bound : offset < 3 ^ round

namespace Cursor

def advance (C : Cursor) : Cursor :=
  if h : C.offset + 1 < 3 ^ C.round then
    ⟨C.round, C.offset + 1, h⟩
  else
    ⟨C.round + 1, 0, by positivity⟩

theorem advance_weight (C : Cursor) :
    3 ^ C.advance.round + 2 * C.advance.offset = 3 ^ C.round + 2 * C.offset + 2 := by
  dsimp [advance]
  split_ifs with h
  · simp
    omega
  · simp only
    have hlast : C.offset + 1 = 3 ^ C.round := by have := C.bound; omega
    rw [pow_succ]
    omega

noncomputable def phases (C : Cursor) : Finset ℚ :=
  (Mesh.sequence C.round).partialPhases ((Mesh.sequence C.round).parentPrefix C.offset)

noncomputable def cuts (C : Cursor) : Interval :=
  (Mesh.sequence C.round).nextCuts ((Mesh.sequence C.round).parentAt ⟨C.offset, C.bound⟩)

theorem phases_free (C : Cursor) : APFree C.phases :=
  (Mesh.sequence C.round).partialPhases_free ((Mesh.sequence C.round).prefix_subset _)

theorem phases_dyadic (C : Cursor) : DyadicPhases C.phases (roundExponent (C.round + 1)) :=
  (Mesh.sequence C.round).partialPhases_dyadic ((Mesh.sequence C.round).prefix_subset _)

theorem phases_card (C : Cursor) : C.phases.card = 3 ^ C.round + 2 * C.offset := by
  rw [phases, Mesh.partialPhases_card _ (Mesh.prefix_subset _ _), Mesh.prefix_card,
    min_eq_left C.bound.le]

theorem phases_advance (C : Cursor) :
    C.advance.phases = insert C.cuts.2 (insert C.cuts.1 C.phases) := by
  let M := Mesh.sequence C.round
  let i : Fin (3 ^ C.round) := ⟨C.offset, C.bound⟩
  have hstep := M.partialPhases_prefix_succ i
  by_cases h : C.offset + 1 < 3 ^ C.round
  · have hnext : C.advance = ⟨C.round, C.offset + 1, h⟩ := by simp [advance, h]
    rw [hnext]
    exact hstep
  · have hlast : C.offset + 1 = 3 ^ C.round := by have := C.bound; omega
    have hstep' : M.next.phases = insert C.cuts.2 (insert C.cuts.1 C.phases) := by
      change M.partialPhases (M.parentPrefix (C.offset + 1)) = _ at hstep
      rw [hlast, M.prefix_full] at hstep
      rw [M.next_phases]
      exact hstep
    have hnext : C.advance = ⟨C.round + 1, 0, by positivity⟩ := by simp [advance, h]
    rw [hnext]
    change (Mesh.sequence (C.round + 1)).partialPhases
      ((Mesh.sequence (C.round + 1)).parentPrefix 0) = _
    rw [Mesh.prefix_zero]
    simp only [Mesh.partialPhases, selectedPhases, Finset.biUnion_empty, Finset.union_empty]
    exact hstep'

def sequence : ℕ → Cursor
  | 0 => ⟨0, 0, by decide⟩
  | n + 1 => (sequence n).advance

theorem sequence_weight (n : ℕ) :
    3 ^ (sequence n).round + 2 * (sequence n).offset = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sequence, advance_weight, ih]
    omega

end Cursor

/-- The phase grid after exactly `n` individual leaf splits. -/
noncomputable def splitPhases (n : ℕ) : Finset ℚ := (Cursor.sequence n).phases

noncomputable def splitCuts (n : ℕ) : Interval := (Cursor.sequence n).cuts

theorem splitPhases_card (n : ℕ) : (splitPhases n).card = 2 * n + 1 := by
  rw [splitPhases, Cursor.phases_card, Cursor.sequence_weight]

theorem splitPhases_succ (n : ℕ) :
    splitPhases (n + 1) = insert (splitCuts n).2 (insert (splitCuts n).1 (splitPhases n)) :=
  (Cursor.sequence n).phases_advance

theorem splitCuts_lt (n : ℕ) : (splitCuts n).1 < (splitCuts n).2 :=
  ((Mesh.sequence (Cursor.sequence n).round).nextCuts_valid _
    ((Mesh.sequence (Cursor.sequence n).round).parentAt_mem _)).2.1

theorem splitCuts_notMem (n : ℕ) :
    (splitCuts n).1 ∉ splitPhases n ∧ (splitCuts n).2 ∉ splitPhases n := by
  have hcard := splitPhases_card (n + 1)
  rw [splitPhases_succ] at hcard
  have hbound1 := Finset.card_insert_le (splitCuts n).1 (splitPhases n)
  have hbound2 := Finset.card_insert_le (splitCuts n).2 (splitPhases n)
  have hcard0 := splitPhases_card n
  constructor
  · intro hmem
    rw [Finset.insert_eq_of_mem hmem] at hcard
    omega
  · intro hmem
    rw [Finset.card_insert_of_mem (Finset.mem_insert_of_mem hmem)] at hcard
    omega

theorem splitPhases_free (n : ℕ) : APFree (splitPhases n) := (Cursor.sequence n).phases_free

theorem splitPhases_dyadic (n : ℕ) :
    DyadicPhases (splitPhases n) (roundExponent ((Cursor.sequence n).round + 1)) :=
  (Cursor.sequence n).phases_dyadic

theorem splitPhases_denominator_bound (n : ℕ) :
    2 ^ roundExponent ((Cursor.sequence n).round + 1) ≤
      2 ^ 48 * (splitPhases n).card ^ 11 := by
  let r := (Cursor.sequence n).round
  have hcard : 3 ^ r ≤ (splitPhases n).card := by
    change 3 ^ (Cursor.sequence n).round ≤ (splitPhases n).card
    rw [splitPhases, Cursor.phases_card]
    omega
  have hbase : (2 : ℕ) ^ 16 ≤ 3 ^ 11 := by norm_num
  have hp := Nat.pow_le_pow_left hbase r
  have hc := Nat.pow_le_pow_left hcard 11
  have hpower : ((3 : ℕ) ^ r) ^ 11 = ((3 : ℕ) ^ 11) ^ r := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    omega
  change 2 ^ (16 * (r + 1) + 32) ≤ _
  rw [show 16 * (r + 1) + 32 = 48 + 16 * r by omega, pow_add, pow_mul]
  rw [hpower] at hc
  exact Nat.mul_le_mul_left _ (hp.trans hc)

theorem splitPhases_zero : splitPhases 0 = {1} := by
  simp [splitPhases, Cursor.sequence, Cursor.phases, Mesh.sequence,
    Mesh.prefix_zero, Mesh.partialPhases, selectedPhases, Mesh.phases, Mesh.initial]

theorem splitPhases_monotone : Monotone splitPhases := by
  apply monotone_nat_of_le_succ
  intro n
  rw [splitPhases_succ]
  exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)

theorem one_mem_splitPhases (n : ℕ) : (1 : ℚ) ∈ splitPhases n :=
  splitPhases_monotone (Nat.zero_le n) (by rw [splitPhases_zero]; simp)

open Classical

noncomputable def completedSplits (k : ℕ) : ℕ :=
  ((Finset.range k).filter splitAtLayer).card

theorem completedSplits_succ (k : ℕ) :
    completedSplits (k + 1) = completedSplits k + if splitAtLayer k then 1 else 0 := by
  classical
  by_cases h : splitAtLayer k <;>
    simp [completedSplits, Finset.range_add_one, Finset.filter_insert, h, Finset.mem_filter, Finset.mem_range]

theorem completedSplits_monotone : Monotone completedSplits := by
  apply monotone_nat_of_le_succ
  intro k
  rw [completedSplits_succ]
  omega

/-- The grid and middle child at each numerical layer in the construction timetable. -/
noncomputable def evolution : PhaseEvolution where
  phases k := splitPhases (completedSplits k)
  middleChild k := if splitAtLayer k then some (splitCuts (completedSplits k)) else none

theorem evolution_phases_card (k : ℕ) :
    (evolution.phases k).card = 2 * completedSplits k + 1 :=
  splitPhases_card _

theorem evolution_phases_free (k : ℕ) : APFree (evolution.phases k) := splitPhases_free _

theorem evolution_phases_succ (k : ℕ) :
    evolution.phases (k + 1) = if splitAtLayer k then
      insert (splitCuts (completedSplits k)).2
        (insert (splitCuts (completedSplits k)).1 (evolution.phases k))
      else evolution.phases k := by
  classical
  by_cases h : splitAtLayer k <;>
    simp [evolution, completedSplits_succ, h, splitPhases_succ]

theorem evolution_phases_monotone : Monotone evolution.phases :=
  splitPhases_monotone.comp completedSplits_monotone

theorem evolution_one_mem (k : ℕ) : (1 : ℚ) ∈ evolution.phases k := one_mem_splitPhases _

theorem evolution_rayBirth_of_new {k : ℕ} {a : ℚ}
    (hnew : a ∈ evolution.phases (k + 1)) (hold : a ∉ evolution.phases k) :
    evolution.rayBirth a = k + 1 := by
  change sInf {j : ℕ | a ∈ evolution.phases j} = k + 1
  apply le_antisymm (Nat.sInf_le hnew)
  apply le_csInf ⟨k + 1, hnew⟩
  intro j hj
  by_contra hle
  have hjk : j ≤ k := by omega
  exact hold (evolution_phases_monotone hjk hj)

theorem evolution_split_birth (k : ℕ) (hk : splitAtLayer k) :
    evolution.rayBirth (splitCuts (completedSplits k)).1 = k + 1 ∧
      evolution.rayBirth (splitCuts (completedSplits k)).2 = k + 1 := by
  have hnot := splitCuts_notMem (completedSplits k)
  constructor
  · apply evolution_rayBirth_of_new _ hnot.1
    rw [evolution_phases_succ, ite_eq_left hk]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · apply evolution_rayBirth_of_new _ hnot.2
    rw [evolution_phases_succ, ite_eq_left hk]
    exact Finset.mem_insert_self _ _

end Erdos197Density.PhaseGrid

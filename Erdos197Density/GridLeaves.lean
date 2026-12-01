import Erdos197Density.GridConstruction

namespace Erdos197Density.PhaseGrid
namespace Mesh

noncomputable def partialLeaves {r : ℕ} (M : Mesh r) (parents : Finset Interval) : Finset Interval :=
  (M.leaves \ parents) ∪ refinedLeaves parents M.nextCuts

theorem partialLeaves_phases {r : ℕ} (M : Mesh r) {parents : Finset Interval}
    (hp : parents ⊆ M.leaves) :
    (M.partialLeaves parents).image Prod.fst = M.partialPhases parents := by
  rw [partialLeaves, Finset.image_union, refined_left_endpoints]
  change ((M.leaves \ parents).image Prod.fst ∪
    (parents.image Prod.fst ∪ parents.biUnion (fun p => {(M.nextCuts p).1, (M.nextCuts p).2}))) = _
  rw [← Finset.union_assoc, ← Finset.image_union, Finset.sdiff_union_of_subset hp]
  rfl

theorem partialLeaves_bounds {r : ℕ} (M : Mesh r) {parents : Finset Interval}
    (hp : parents ⊆ M.leaves) :
    ∀ p ∈ M.partialLeaves parents, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 2 := by
  intro p hmem
  rcases Finset.mem_union.mp hmem with hmem | hmem
  · exact M.bounds p (Finset.mem_sdiff.mp hmem).1
  · exact refined_bounds (fun p hq => ⟨(M.bounds p (hp hq)).1, (M.bounds p (hp hq)).2.2⟩)
      (fun p hq => M.nextCuts_valid p (hp hq)) p hmem

theorem partialLeaves_separated {r : ℕ} (M : Mesh r) {parents : Finset Interval}
    (hp : parents ⊆ M.leaves) :
    (M.partialLeaves parents : Set Interval).Pairwise
      (fun p q => p.2 ≤ q.1 ∨ q.2 ≤ p.1) := by
  have hcross : ∀ p ∈ M.leaves \ parents, ∀ q ∈ refinedLeaves parents M.nextCuts,
      p.2 ≤ q.1 ∨ q.2 ≤ p.1 := by
    intro p hpmem q hqmem
    obtain ⟨t, ht, hqt⟩ := Finset.mem_biUnion.mp hqmem
    have hpb := Finset.mem_sdiff.mp hpmem
    have hpt : p ≠ t := by intro h; exact hpb.2 (h ▸ ht)
    have hqb := children_inside (M.nextCuts_valid t (hp ht)) hqt
    rcases M.separated hpb.1 (hp ht) hpt with hs | hs
    · exact Or.inl (hs.trans hqb.1)
    · exact Or.inr (hqb.2.2.trans hs)
  intro p hpmem q hqmem hpq
  rcases Finset.mem_union.mp hpmem with hpmem | hpmem <;>
    rcases Finset.mem_union.mp hqmem with hqmem | hqmem
  · exact M.separated (Finset.mem_sdiff.mp hpmem).1 (Finset.mem_sdiff.mp hqmem).1 hpq
  · exact hcross p hpmem q hqmem
  · exact (hcross q hqmem p hpmem).symm
  · exact refined_separated (M.separated.mono hp)
      (fun p hq => M.nextCuts_valid p (hp hq)) hpmem hqmem hpq

theorem partialLeaves_cover {r : ℕ} (M : Mesh r) (parents : Finset Interval) :
    ∀ x : ℚ, 1 ≤ x → x < 2 → ∃ p ∈ M.partialLeaves parents, p.1 ≤ x ∧ x < p.2 := by
  intro x hx1 hx2
  obtain ⟨p, hpmem, hpx, hxp⟩ := M.cover x hx1 hx2
  by_cases hp : p ∈ parents
  · by_cases hxa : x < (M.nextCuts p).1
    · refine ⟨(p.1, (M.nextCuts p).1), Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩), hpx, hxa⟩
      simp [children]
    · by_cases hxc : x < (M.nextCuts p).2
      · refine ⟨((M.nextCuts p).1, (M.nextCuts p).2), Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩), le_of_not_gt hxa, hxc⟩
        simp [children]
      · refine ⟨((M.nextCuts p).2, p.2), Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩), le_of_not_gt hxc, hxp⟩
        simp [children]
  · exact ⟨p, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hpmem, hp⟩), hpx, hxp⟩

theorem partialLeaves_card {r : ℕ} (M : Mesh r) {parents : Finset Interval}
    (hp : parents ⊆ M.leaves) :
    (M.partialLeaves parents).card = 3 ^ r + 2 * parents.card := by
  have hinj := left_endpoint_inj (M.partialLeaves_separated hp)
    (fun p hq => (M.partialLeaves_bounds hp p hq).2.1)
  have hc := Finset.card_image_of_injOn hinj
  rw [M.partialLeaves_phases hp, M.partialPhases_card hp] at hc
  exact hc.symm

theorem partialLeaves_coarse_lengths {r : ℕ} (M : Mesh r) {parents : Finset Interval}
    (hp : parents ⊆ M.leaves) {p : Interval} (hmem : p ∈ M.partialLeaves parents) :
    1 / 6 ≤ (p.2 - p.1) * (3 : ℚ) ^ r ∧ (p.2 - p.1) * (3 : ℚ) ^ r ≤ 2 := by
  rcases Finset.mem_union.mp hmem with hmem | hmem
  · have hnorm := M.lengths p (Finset.mem_sdiff.mp hmem).1
    have ha := lengthAllowance_bounds r
    constructor <;> linarith
  · obtain ⟨q, hq, hchild⟩ := Finset.mem_biUnion.mp hmem
    have hnorm := normalized_child_bounds r (M.lengths q (hp hq))
      (children_length_bounds (M.nextCuts_valid q (hp hq)) hchild)
    have ha := lengthAllowance_bounds (r + 1)
    rw [pow_succ] at hnorm
    constructor <;> nlinarith

/-- At every intermediate state each leaf has length comparable to the reciprocal leaf count. -/
theorem partialLeaves_length_bounds {r : ℕ} (M : Mesh r) {parents : Finset Interval}
    (hp : parents ⊆ M.leaves) {p : Interval} (hmem : p ∈ M.partialLeaves parents) :
    1 / (6 * (M.partialPhases parents).card : ℚ) ≤ p.2 - p.1 ∧
      p.2 - p.1 ≤ 6 / ((M.partialPhases parents).card : ℚ) := by
  let m := (M.partialPhases parents).card
  have hcoarse := M.partialLeaves_coarse_lengths hp hmem
  have hlen : 0 < p.2 - p.1 := by have := (M.partialLeaves_bounds hp p hmem).2.1; linarith
  have hcount : 3 ^ r ≤ m ∧ m ≤ 3 ^ (r + 1) := by
    dsimp [m]
    rw [M.partialPhases_card hp, pow_succ]
    have hc := Finset.card_le_card hp
    rw [M.cardinality] at hc
    omega
  have hcount0 : (0 : ℚ) < m := by
    have hpos : 0 < (3 : ℕ) ^ r := by positivity
    exact_mod_cast (hpos.trans_le hcount.1)
  have hlo : (3 : ℚ) ^ r ≤ (m : ℚ) := by exact_mod_cast hcount.1
  have hhi : (m : ℚ) ≤ (3 : ℚ) ^ (r + 1) := by exact_mod_cast hcount.2
  rw [pow_succ] at hhi
  have hmullo := mul_le_mul_of_nonneg_left hlo hlen.le
  have hmulhi := mul_le_mul_of_nonneg_left hhi hlen.le
  constructor
  · apply (div_le_iff₀ (by positivity : (0 : ℚ) < 6 * m)).mpr
    nlinarith
  · apply (le_div_iff₀ hcount0).mpr
    nlinarith

end Mesh

namespace Cursor

noncomputable def leaves (C : Cursor) : Finset Interval :=
  (Mesh.sequence C.round).partialLeaves ((Mesh.sequence C.round).parentPrefix C.offset)

theorem leaves_phases (C : Cursor) : C.leaves.image Prod.fst = C.phases :=
  (Mesh.sequence C.round).partialLeaves_phases ((Mesh.sequence C.round).prefix_subset _)

theorem leaves_card (C : Cursor) : C.leaves.card = C.phases.card := by
  rw [leaves, Mesh.partialLeaves_card _ (Mesh.prefix_subset _ _), Mesh.prefix_card,
    min_eq_left C.bound.le, C.phases_card]

theorem leaves_length_bounds (C : Cursor) {p : Interval} (hp : p ∈ C.leaves) :
    1 / (6 * C.phases.card : ℚ) ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ 6 / (C.phases.card : ℚ) :=
  (Mesh.sequence C.round).partialLeaves_length_bounds ((Mesh.sequence C.round).prefix_subset _) hp

end Cursor
end Erdos197Density.PhaseGrid

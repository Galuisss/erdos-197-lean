import Erdos197Density.Binary
import Erdos197Density.Statements

namespace Erdos197Density

open Filter
open scoped Topology

/-- Endpoints for the separated blocks used at the doubling threshold. -/
structure DoublingBlocks where
  start : ℕ → ℕ
  previousEnd : ℕ → ℕ
  positive : ∀ j, 0 < previousEnd j
  gap : ∀ j, 2 * previousEnd j < start j
  endpoint : ∀ j, previousEnd (j + 1) + previousEnd j + 1 = 2 * start j

namespace DoublingBlocks

variable (D : DoublingBlocks)

def carrier : Set ℕ :=
  {n | ∃ j, D.start j ≤ n ∧ n ≤ D.previousEnd (j + 1)}

theorem start_le_end (j : ℕ) : D.start j ≤ D.previousEnd (j + 1) := by
  have := D.gap j
  have := D.endpoint j
  omega

theorem previousEnd_strictMono : StrictMono D.previousEnd := by
  apply strictMono_nat_of_lt_succ
  intro j
  have := D.gap j
  have := D.start_le_end j
  omega

theorem start_strictMono : StrictMono D.start := by
  apply strictMono_nat_of_lt_succ
  intro j
  have := D.start_le_end j
  have := D.gap (j + 1)
  omega

theorem index_le_of_le {i j x y : ℕ}
    (hx : D.start i ≤ x ∧ x ≤ D.previousEnd (i + 1))
    (hy : D.start j ≤ y ∧ y ≤ D.previousEnd (j + 1)) (hxy : x ≤ y) : i ≤ j := by
  by_contra h
  have hi : j + 1 ≤ i := by omega
  have := D.previousEnd_strictMono.monotone hi
  have := D.gap i
  omega

theorem index_unique {i j n : ℕ}
    (hi : D.start i ≤ n ∧ n ≤ D.previousEnd (i + 1))
    (hj : D.start j ≤ n ∧ n ≤ D.previousEnd (j + 1)) : i = j :=
  le_antisymm (D.index_le_of_le hi hj le_rfl) (D.index_le_of_le hj hi le_rfl)

/-- Every progression in the union lies in one finite block. -/
theorem progression_internal {x y z : ℕ}
    (hx : x ∈ D.carrier) (hy : y ∈ D.carrier) (hz : z ∈ D.carrier)
    (hxy : x < y) (hap : x + z = 2 * y) :
    ∃ j, (D.start j ≤ x ∧ x ≤ D.previousEnd (j + 1)) ∧
      (D.start j ≤ y ∧ y ≤ D.previousEnd (j + 1)) ∧
      (D.start j ≤ z ∧ z ≤ D.previousEnd (j + 1)) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  obtain ⟨k, hk⟩ := hz
  have hyz : y < z := by omega
  have hjk := D.index_le_of_le hj hk hyz.le
  have hik := D.index_le_of_le hi hk (by omega)
  have hj_eq : j = k := by
    by_contra h
    have hjk' : j + 1 ≤ k := by omega
    have := D.previousEnd_strictMono.monotone hjk'
    have := D.gap k
    omega
  subst j
  have hi_eq : i = k := by
    by_contra h
    have hik' : i + 1 ≤ k := by omega
    have := D.previousEnd_strictMono.monotone hik'
    have := D.endpoint k
    omega
  subst i
  exact ⟨k, hi, hj, hk⟩

noncomputable section
open Classical

def blockIndex (n : ℕ) : ℕ :=
  if hn : n ∈ D.carrier then Classical.choose hn else 0

theorem blockIndex_spec {n : ℕ} (hn : n ∈ D.carrier) :
    D.start (D.blockIndex n) ≤ n ∧ n ≤ D.previousEnd (D.blockIndex n + 1) := by
  simpa [blockIndex, hn] using Classical.choose_spec hn

theorem blockIndex_eq {j n : ℕ}
    (hn : D.start j ≤ n ∧ n ≤ D.previousEnd (j + 1)) : D.blockIndex n = j :=
  D.index_unique (D.blockIndex_spec ⟨j, hn⟩) hn

/-- Admissible finite block orders combine into an admissible rank. -/
theorem permutable
    (finite_rank : ∀ S : Finset ℕ, ∃ rank, Admissible (S : Set ℕ) rank) :
    Permutable D.carrier := by
  choose rank hrank using fun j => finite_rank (Finset.Icc (D.start j)
    (D.previousEnd (j + 1)))
  let globalRank := fun n => Nat.pair (D.blockIndex n) (rank (D.blockIndex n) n)
  refine ⟨?_, globalRank, ?_, ?_⟩
  · intro n hn
    obtain ⟨j, hj⟩ := hn
    have := D.positive j
    have := D.gap j
    change 1 ≤ n
    omega
  · intro x hx y hy heq
    obtain ⟨hindex, hr⟩ := Nat.pair_eq_pair.mp heq
    have hx' := D.blockIndex_spec hx
    have hy' := D.blockIndex_spec hy
    have hmemx : x ∈ (Finset.Icc (D.start (D.blockIndex x))
        (D.previousEnd (D.blockIndex x + 1)) : Set ℕ) := by simpa using hx'
    have hmemy : y ∈ (Finset.Icc (D.start (D.blockIndex x))
        (D.previousEnd (D.blockIndex x + 1)) : Set ℕ) := by simpa [hindex] using hy'
    apply (hrank (D.blockIndex x)).inj hmemx hmemy
    simpa [hindex] using hr
  · intro x y z hx hy hz hxy hap
    obtain ⟨j, hjx, hjy, hjz⟩ := D.progression_internal hx hy hz hxy hap
    have hix := D.blockIndex_eq hjx
    have hiy := D.blockIndex_eq hjy
    have hiz := D.blockIndex_eq hjz
    change Nat.pair _ _ < Nat.pair _ _ ↔ Nat.pair _ _ < Nat.pair _ _
    rw [hix, hiy, hiz]
    have pair_lt : ∀ a b, Nat.pair j a < Nat.pair j b ↔ a < b := by
      intro a b
      exact (show StrictMono (Nat.pair j) from fun _ _ h =>
        Nat.pair_lt_pair_right j h).lt_iff_lt
    rw [pair_lt, pair_lt]
    apply (hrank j).mid x y z
    · simpa using hjx
    · simpa using hjy
    · simpa using hjz
    · exact hxy
    · exact hap

theorem carrier_in_window {j n : ℕ}
    (hn : D.start j ≤ n ∧ n ≤ 2 * D.start j) :
    n ∈ D.carrier ↔ n ≤ D.previousEnd (j + 1) := by
  constructor
  · rintro ⟨i, hi⟩
    have hij : i ≤ j := by
      by_contra h
      have hji : j + 1 ≤ i := by omega
      have := D.previousEnd_strictMono.monotone hji
      have := D.start_le_end j
      have := D.gap i
      omega
    exact hi.2.trans (D.previousEnd_strictMono.monotone (Nat.add_le_add_right hij 1))
  · exact fun h => ⟨j, hn.1, h⟩

/-- The closed doubling window has exactly the prescribed number of holes. -/
theorem missingCount_eq (j : ℕ) :
    missingCount D.carrier (D.start j) (2 * D.start j) = D.previousEnd j + 1 := by
  have ha : 1 ≤ D.start j := by
    have := D.positive j
    have := D.gap j
    omega
  have hfin : ((Finset.Icc (max 1 (D.start j)) (2 * D.start j)).filter
      (· ∈ positiveComplement D.carrier)) =
      Finset.Icc (D.previousEnd (j + 1) + 1) (2 * D.start j) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, positiveComplement, Set.mem_sdiff,
      Positives, Set.mem_Ici, max_eq_right ha]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hpos, hnot⟩
      have hbound : ¬ n ≤ D.previousEnd (j + 1) := fun h => hnot ⟨j, hlo, h⟩
      exact ⟨by omega, hhi⟩
    · rintro ⟨hlo, hhi⟩
      have hstart := D.start_le_end j
      refine ⟨⟨by omega, hhi⟩, by omega, ?_⟩
      intro hmem
      have := (D.carrier_in_window ⟨by omega, hhi⟩).mp hmem
      omega
  rw [missingCount, intervalCount, hfin, Nat.card_Icc]
  have := D.endpoint j
  omega

end
end DoublingBlocks

private theorem exists_doubling_start (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
    (b : ℕ) : ∃ a : ℕ, 2 * b < a ∧ (b + 1 : ℝ) < h a := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hh.eventually_gt_atTop (b + 1 : ℝ))
  exact ⟨max M (2 * b + 1), by omega, hM _ (le_max_left _ _)⟩

/-- The threshold two in the window theorem is attained by separated finite blocks. -/
theorem doubling_sharpness : DoublingSharpnessStatement := by
  classical
  intro h hh
  let a : ℕ → ℕ := fun b => Classical.choose (exists_doubling_start h hh b)
  have ha : ∀ b, 2 * b < a b ∧ (b + 1 : ℝ) < h (a b) :=
    fun b => Classical.choose_spec (exists_doubling_start h hh b)
  let b : ℕ → ℕ := Nat.rec 1 (fun _ v => 2 * a v - v - 1)
  have hb : ∀ j, b (j + 1) + b j + 1 = 2 * a (b j) := by
    intro j
    change 2 * a (b j) - b j - 1 + b j + 1 = 2 * a (b j)
    have := (ha (b j)).1
    omega
  have hbpos : ∀ j, 0 < b j := by
    intro j
    induction j with
    | zero => exact Nat.zero_lt_one
    | succ j ih =>
      have := hb j
      have := (ha (b j)).1
      omega
  let D : DoublingBlocks :=
    { start := fun j => a (b j)
      previousEnd := b
      positive := hbpos
      gap := fun j => (ha (b j)).1
      endpoint := hb }
  refine ⟨D.carrier, D.permutable finite_admissible, ?_⟩
  apply frequently_atTop.mpr
  intro M
  refine ⟨D.start M, D.start_strictMono.le_apply, ?_⟩
  rw [D.missingCount_eq M]
  exact_mod_cast (ha (b M)).2

end Erdos197Density

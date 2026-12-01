import Erdos197Density.Residues
import Erdos197Density.Counting

namespace Erdos197Density

noncomputable section
open Classical

/-- Two closed pieces overlap in at most their common endpoint. -/
theorem intervalCount_two_parts_le (S : Set ℕ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    intervalCount S a b + intervalCount S b c ≤ intervalCount S a c + 1 := by
  let A := (Finset.Icc (max 1 a) b).filter (· ∈ S)
  let B := (Finset.Icc (max 1 b) c).filter (· ∈ S)
  let C := (Finset.Icc (max 1 a) c).filter (· ∈ S)
  have hu : A ∪ B ⊆ C := by
    intro n hn
    rcases Finset.mem_union.mp hn with hn | hn
    · rcases Finset.mem_filter.mp hn with ⟨hn, hS⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hbc⟩, hS⟩
    · rcases Finset.mem_filter.mp hn with ⟨hn, hS⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨(max_le_max_left 1 hab).trans (Finset.mem_Icc.mp hn).1,
          (Finset.mem_Icc.mp hn).2⟩, hS⟩
  have hi : A ∩ B ⊆ {b} := by
    intro n hn
    rcases Finset.mem_inter.mp hn with ⟨hA, hB⟩
    have hnle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hA).1).2
    have hnge := (le_max_right 1 b).trans
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hB).1).1
    exact Finset.mem_singleton.mpr (by omega)
  have hu' := Finset.card_le_card hu
  have hi' : (A ∩ B).card ≤ 1 := by simpa using Finset.card_le_card hi
  have heq := Finset.card_union_add_card_inter A B
  change A.card + B.card ≤ C.card + 1
  omega

theorem intervalResidueCount_two_parts_le (S : Set ℕ) {a b c q r : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    intervalResidueCount S a b q r + intervalResidueCount S b c q r ≤
      intervalResidueCount S a c q r + 1 :=
  intervalCount_two_parts_le _ hab hbc

/-- Three closed pieces cost at most two repeated endpoints. -/
theorem intervalResidueCount_three_parts_le (S : Set ℕ) {a b c d q r : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    intervalResidueCount S a b q r + intervalResidueCount S b c q r +
      intervalResidueCount S c d q r ≤ intervalResidueCount S a d q r + 2 := by
  have h₁ := intervalResidueCount_two_parts_le S (q := q) (r := r) hab hbc
  have h₂ := intervalResidueCount_two_parts_le S (q := q) (r := r) (hab.trans hbc) hcd
  omega

@[simp] theorem intervalResidueCount_positiveComplement (S : Set ℕ) (a b q r : ℕ) :
    intervalResidueCount (positiveComplement S) a b q r =
      intervalResidueCount Sᶜ a b q r := by
  unfold intervalResidueCount intervalCount
  congr 1
  ext n
  by_cases hn : n ∈ Finset.Icc (max 1 a) b
  · have hpos : 1 ≤ n := (le_max_left 1 a).trans (Finset.mem_Icc.mp hn).1
    simp [hn, positiveComplement, Positives, hpos]
  · simp [hn]

end
end Erdos197Density

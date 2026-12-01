import Erdos197Density.StoppingCuts
import Erdos197Density.ResidueAsymptotics

namespace Erdos197Density

noncomputable section
open Classical

/-- The half/full threshold race retains both upper bounds and has a winning class. -/
theorem exists_alpha_dual_cut {S : Set ℕ} {rank : ℕ → ℕ} (h : Admissible S rank)
    {X q : ℕ}
    (hhalfpos : ∀ r : Fin (3 * q), 0 < intervalResidueCount Positives 1 (X / 2) (3 * q) r)
    (hattain : ∃ r : Fin (3 * q), 25 * intervalResidueCount Positives 1 X (3 * q) r ≤
      41 * intervalResidueCount S 1 X (3 * q) r) :
    ∃ cut : ℕ,
      (∀ r : Fin (3 * q), 41 * intervalResidueCount (rankPrefix S rank cut) 1 (X / 2) (3 * q) r ≤
        16 * intervalResidueCount Positives 1 (X / 2) (3 * q) r + 40) ∧
      (∀ r : Fin (3 * q), 41 * intervalResidueCount (rankPrefix S rank cut) 1 X (3 * q) r ≤
        25 * intervalResidueCount Positives 1 X (3 * q) r + 40) ∧
      ((∃ r : Fin (3 * q), 16 * intervalResidueCount Positives 1 (X / 2) (3 * q) r ≤
          41 * intervalResidueCount (rankPrefix S rank cut) 1 (X / 2) (3 * q) r) ∨
       (∃ r : Fin (3 * q), 25 * intervalResidueCount Positives 1 X (3 * q) r ≤
          41 * intervalResidueCount (rankPrefix S rank cut) 1 X (3 * q) r)) := by
  let E := fun a : Bool × Fin (3 * q) =>
    (Finset.Icc 1 (if a.1 then X else X / 2)).filter (fun y => y % (3 * q) = a.2.val)
  let F := fun a : Bool × Fin (3 * q) => (E a).filter (· ∈ S)
  let weight := fun b : Bool => if b then 25 else 16
  let threshold := fun a : Bool × Fin (3 * q) => (weight a.1 * (E a).card + 40) / 41
  have hE : ∀ a : Bool × Fin (3 * q), (E a).card =
      intervalResidueCount Positives 1 (if a.1 then X else X / 2) (3 * q) a.2 := by
    intro a
    exact (intervalResidueCount_positives_eq_filter le_rfl a.2.isLt).symm
  have hFcount : ∀ a : Bool × Fin (3 * q), (F a).card =
      intervalResidueCount S 1 (if a.1 then X else X / 2) (3 * q) a.2 := by
    intro a
    exact (intervalResidueCount_eq_filter S le_rfl a.2.isLt).symm
  have hEpos : ∀ a : Bool × Fin (3 * q), 0 < (E a).card := by
    rintro ⟨b, r⟩
    have hhalf := hhalfpos r
    have hEf : (E (false, r)).card = intervalResidueCount Positives 1 (X / 2) (3 * q) r := by
      simpa using hE (false, r)
    rw [← hEf] at hhalf
    cases b
    · exact hhalf
    · have hsub : E (false, r) ⊆ E (true, r) := by
        apply Finset.filter_subset_filter
        exact Finset.Icc_subset_Icc le_rfl (Nat.div_le_self X 2)
      exact hhalf.trans_le (Finset.card_le_card hsub)
  have hpositive : ∀ a, 0 < threshold a := by
    rintro ⟨b, r⟩
    have hh := hEpos (b, r)
    cases b <;> dsimp only [threshold, weight] <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hreal : ∀ a, Set.InjOn rank (F a : Set ℕ) := by
    intro a x hx y hy heq
    exact h.inj (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 heq
  have hreach : ∃ a, threshold a ≤ (F a).card := by
    obtain ⟨r, hr⟩ := hattain
    have hEt : (E (true, r)).card = intervalResidueCount Positives 1 X (3 * q) r := by
      simpa using hE (true, r)
    have hFt : (F (true, r)).card = intervalResidueCount S 1 X (3 * q) r := by
      simpa using hFcount (true, r)
    rw [← hEt, ← hFt] at hr
    refine ⟨(true, r), ?_⟩
    dsimp only [threshold, weight]
    simp only [ite_true]
    omega
  obtain ⟨cut, _, _, hupper, winner, hwinner⟩ := exists_first_rank_cut F rank hreal threshold hpositive hreach
  have hvisit : ∀ a : Bool × Fin (3 * q), ((F a).filter (fun n => rank n < cut)).card =
      intervalResidueCount (rankPrefix S rank cut) 1 (if a.1 then X else X / 2) (3 * q) a.2 := by
    intro a
    rw [intervalResidueCount_eq_filter _ le_rfl a.2.isLt]
    congr 1
    ext n
    constructor
    · intro hn
      obtain ⟨hnF, hncut⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnE, hnS⟩ := Finset.mem_filter.mp hnF
      exact Finset.mem_filter.mpr ⟨hnE, hnS, hncut⟩
    · intro hn
      obtain ⟨hnE, hnS, hncut⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hnE, hnS⟩, hncut⟩
  have hlinUpper : ∀ a, 41 * intervalResidueCount (rankPrefix S rank cut) 1
      (if a.1 then X else X / 2) (3 * q) a.2 ≤ weight a.1 * (E a).card + 40 := by
    intro a
    have hh := hupper a
    rw [hvisit] at hh
    dsimp only [threshold] at hh
    omega
  have hlinWinner : weight winner.1 * (E winner).card ≤ 41 * intervalResidueCount (rankPrefix S rank cut) 1
      (if winner.1 then X else X / 2) (3 * q) winner.2 := by
    rw [hvisit] at hwinner
    dsimp only [threshold] at hwinner
    omega
  refine ⟨cut, ?_, ?_, ?_⟩
  · intro r
    have hh := hlinUpper (false, r)
    rw [hE] at hh
    exact hh
  · intro r
    have hh := hlinUpper (true, r)
    rw [hE] at hh
    exact hh
  · rcases winner with ⟨b, r⟩
    rw [hE] at hlinWinner
    cases b
    · exact Or.inl ⟨r, hlinWinner⟩
    · exact Or.inr ⟨r, hlinWinner⟩

end
end Erdos197Density

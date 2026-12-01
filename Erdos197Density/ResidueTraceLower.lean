import Erdos197Density.IntervalRowLimits

namespace Erdos197Density

noncomputable section
open Classical

/-- A trace's multiplicative window lies inside the physical residue window apart from two endpoints. -/
theorem trace_missingCount_le_residue_add_two (S : Set ℕ) {q r N C : ℕ}
    (hq : 0 < q) (hr : r < q) (hNq : q ≤ N) :
    missingCount (ResidueTrace S q r) (N / q) (C * (N / q)) ≤
      intervalResidueCount Sᶜ N (C * N) q r + 2 := by
  let A := N / q
  have hA : 1 ≤ A := (Nat.le_div_iff_mul_le hq).mpr (by omega)
  have hN : 1 ≤ N := hq.trans_le hNq
  let F := (Finset.Icc A (C * A)).filter (· ∈ positiveComplement (ResidueTrace S q r))
  let Good := F.filter (fun n => A < n ∧ n < C * A)
  let T := (Finset.Icc N (C * N)).filter (fun x => x ∉ S ∧ x % q = r)
  have hF : F.card = missingCount (ResidueTrace S q r) A (C * A) := by
    simp only [F, missingCount, intervalCount, max_eq_right hA]
  have hT : T.card = intervalResidueCount Sᶜ N (C * N) q r := by
    unfold intervalResidueCount intervalCount
    rw [max_eq_right hN]
    congr 1
    ext n
    simp only [T, Finset.mem_filter, Set.mem_ofPred_eq, Set.mem_compl_iff, Nat.mod_eq_of_lt hr]
  have hbadsub : F \ Good ⊆ {A, C * A} := by
    intro n hn
    obtain ⟨hnF, hnGood⟩ := Finset.mem_sdiff.mp hn
    have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hnF).1
    have hnBad : ¬ (A < n ∧ n < C * A) := fun h => hnGood (Finset.mem_filter.mpr ⟨hnF, h⟩)
    have hnEq : n = A ∨ n = C * A := by omega
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hnEq
  have hbad : (F \ Good).card ≤ 2 := by
    have hc := Finset.card_le_card hbadsub
    have hp : ({A, C * A} : Finset ℕ).card ≤ 2 := by
      have hh := Finset.card_insert_le A ({C * A} : Finset ℕ)
      simpa only [Finset.card_singleton] using hh
    exact hc.trans hp
  have hgood : Good.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun n => q * n + r)
    · intro n hn
      obtain ⟨hnF, hnA, hnC⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnI, hnPos, hnNot⟩ := Finset.mem_filter.mp hnF
      have hnS : q * n + r ∉ S := by
        intro hs
        exact hnNot ⟨hA.trans (Finset.mem_Icc.mp hnI).1, hs⟩
      have hqA : q * A ≤ N := by
        dsimp only [A]
        simpa only [Nat.mul_comm] using Nat.div_mul_le_self N q
      have hNupper : N < q * (A + 1) := by
        have hh := Nat.div_add_mod N q
        have hm := Nat.mod_lt N hq
        dsimp only [A]
        nlinarith
      have hnl := Nat.mul_le_mul_left q (show A + 1 ≤ n by omega)
      have hnu := Nat.mul_le_mul_left q (show n + 1 ≤ C * A by omega)
      have hCu := Nat.mul_le_mul_left C hqA
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩, hnS, ?_⟩
      simp only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_eq_of_lt hr]
    · intro n hn m hm heq
      dsimp only at heq
      exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel heq)
  have htotal := Finset.card_le_card_sdiff_add_card (s := F) (t := Good)
  rw [← hF, ← hT]
  omega

end
end Erdos197Density

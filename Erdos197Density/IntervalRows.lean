import Erdos197Density.ExtremalResidues
import Erdos197Density.NumericInterfaces

namespace Erdos197Density

noncomputable section
open Classical

/-- Translating a finite row translates its residue class by the row's base point. -/
theorem interval_row_card (T : Set ℕ) (base length q r : ℕ)
    (hbase : 1 ≤ base) (hr : r < q) :
    (Finset.univ.filter (fun i : Fin length => i.val % q = r ∧ base + i.val ∈ T)).card =
      intervalResidueCount T base (base + length - 1) q (base + r) := by
  have hmod : ∀ i : ℕ, (base + i) % q = (base + r) % q ↔ i % q = r := by
    intro i
    constructor
    · intro hi
      have hh := Nat.ModEq.add_left_cancel' base hi
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr] using hh
    · intro hi
      have hh : i ≡ r [MOD q] := by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr] using hi
      exact hh.add_left base
  unfold intervalResidueCount intervalCount
  apply Finset.card_bij (fun i _ => base + i.val)
  · intro i hi
    obtain ⟨_, himod, hiP⟩ := Finset.mem_filter.mp hi
    simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
    refine ⟨⟨?_, ?_⟩, hiP, (hmod _).mpr himod⟩
    · rw [max_eq_right hbase]
      omega
    · have := i.isLt
      omega
  · intro i hi j hj hij
    apply Fin.ext
    omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hx
    obtain ⟨⟨hxbase, hxend⟩, hxP, hxmod⟩ := hx
    have hxb : base ≤ x := (le_max_right 1 base).trans hxbase
    have hindex : x - base < length := by omega
    have heq : base + (x - base) = x := by omega
    refine ⟨⟨x - base, hindex⟩, ?_, heq⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (hmod (x - base)).mp (by simpa only [heq] using hxmod),
      by simpa only [heq] using hxP⟩

namespace Rows

theorem residueOptionCount_ofRank_none (S : Set ℕ) (rank : ℕ → ℕ)
    (cut base length q r : ℕ) (hbase : 1 ≤ base) (hr : r < q) :
    residueOptionCount (ofRank S rank cut base 1 length) q r none =
      intervalResidueCount Sᶜ base (base + length - 1) q (base + r) := by
  convert interval_row_card Sᶜ base length q r hbase hr using 1
  unfold residueOptionCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp [ofRank]

theorem residueOptionCount_ofRank_true (S : Set ℕ) (rank : ℕ → ℕ)
    (cut base length q r : ℕ) (hbase : 1 ≤ base) (hr : r < q) :
    residueOptionCount (ofRank S rank cut base 1 length) q r (some true) =
      intervalResidueCount (rankPrefix S rank cut) base (base + length - 1) q (base + r) := by
  convert interval_row_card (rankPrefix S rank cut) base length q r hbase hr using 1
  unfold residueOptionCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp [ofRank, rankPrefix]

theorem residueOptionCount_ofRank_false (S : Set ℕ) (rank : ℕ → ℕ)
    (cut base length q r : ℕ) (hbase : 1 ≤ base) (hr : r < q) :
    residueOptionCount (ofRank S rank cut base 1 length) q r (some false) =
      intervalResidueCount (S \ rankPrefix S rank cut) base (base + length - 1) q (base + r) := by
  convert interval_row_card (S \ rankPrefix S rank cut) base length q r hbase hr using 1
  unfold residueOptionCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp [ofRank, rankPrefix]

theorem opportunityCount_interval (base length q r : ℕ) (hbase : 1 ≤ base) (hr : r < q) :
    opportunityCount length q r =
      intervalResidueCount Positives base (base + length - 1) q (base + r) := by
  unfold opportunityCount
  have heq : Finset.univ.filter (fun i : Fin length => i.val % q = r) =
      Finset.univ.filter (fun i : Fin length => i.val % q = r ∧ base + i.val ∈ Positives) := by
    ext i
    have hi : base + i.val ∈ Positives := by change 1 ≤ base + i.val; omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi, and_true]
  rw [heq]
  exact interval_row_card _ base length q r hbase hr

/-- Every genuine interval prefix is a realizable finite row. -/
theorem realizableRow_ofRank {S : Set ℕ} {rank : ℕ → ℕ} (h : Admissible S rank)
    (cut base length : ℕ) :
    RealizableRow length (extend (ofRank S rank cut base 1 length)) :=
  realizableRow_of_prefix (ofRank_admissible h cut base 1 length (by decide))
    (ofRank_isPrefix S rank cut base 1 length)

end Rows
end
end Erdos197Density

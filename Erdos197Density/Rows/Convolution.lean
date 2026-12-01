import Erdos197Density.Rows.Residues

/-! Soundness of the hole-budget convolution used after a residue split. -/

namespace Erdos197Density.Rows

open scoped BigOperators

theorem budget_fold_bound (lengths holes : ℕ → ℕ) (upper budget : ℕ → ℕ → ℕ)
    (classes cap : ℕ)
    (hholes : ∀ residue, residue < classes → holes residue ≤ lengths residue)
    (htotal : (∑ residue ∈ Finset.range classes, holes residue) ≤ cap)
    (hstep : ∀ i, i < classes → ∀ previous current,
      previous ≤ ∑ residue ∈ Finset.range i, lengths residue →
      current ≤ lengths i → previous + current ≤ cap →
      budget i previous + upper i current ≤ budget (i + 1) (previous + current)) :
    (∑ residue ∈ Finset.range classes, upper residue (holes residue)) ≤
      budget classes (∑ residue ∈ Finset.range classes, holes residue) := by
  have hprefixCap (size : ℕ) (hsize : size ≤ classes) :
      (∑ residue ∈ Finset.range size, holes residue) ≤ cap := by
    apply le_trans _ htotal
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsize)
      (fun _ _ _ => Nat.zero_le _)
  have hprefix : ∀ size, size ≤ classes →
      (∑ residue ∈ Finset.range size, upper residue (holes residue)) ≤
        budget size (∑ residue ∈ Finset.range size, holes residue) := by
    intro size
    induction size with
    | zero => simp
    | succ size ih =>
      intro hsize
      have hi := ih (by omega)
      have hlengths : (∑ residue ∈ Finset.range size, holes residue) ≤
          ∑ residue ∈ Finset.range size, lengths residue := by
        apply Finset.sum_le_sum
        intro residue hr
        exact hholes residue (by have := Finset.mem_range.mp hr; omega)
      have hcap : (∑ residue ∈ Finset.range size, holes residue) + holes size ≤ cap := by
        simpa only [Finset.sum_range_succ] using hprefixCap (size + 1) hsize
      have hnext := hstep size (by omega) _ _ hlengths (hholes size (by omega)) hcap
      have hbound := (Nat.add_le_add_right hi (upper size (holes size))).trans hnext
      simpa only [Finset.sum_range_succ] using hbound
  exact hprefix classes le_rfl

theorem residue_budget_bound_valid {kind : ScoreKind} {length modulus gap holes cap : ℕ}
    (hmodulus : 0 < modulus) (hcap : holes ≤ cap)
    (upper budget : ℕ → ℕ → ℕ)
    (hupper : ∀ residue, residue < modulus → ∀ h,
      h ≤ residueLength length modulus residue → h ≤ cap →
      BoundForRows kind gap (residueLength length modulus residue) h
        (upper (residueLength length modulus residue) h))
    (hstep : ∀ i, i < modulus → ∀ previous current,
      previous ≤ ∑ residue ∈ Finset.range i, residueLength length modulus residue →
      current ≤ residueLength length modulus i → previous + current ≤ cap →
      budget i previous + upper (residueLength length modulus i) current ≤
        budget (i + 1) (previous + current)) :
    BoundForRows kind (modulus * gap) length holes (budget modulus holes) := by
  intro w hw hcount
  let rowLength := fun residue => residueLength length modulus residue
  let rowHoles := fun residue => indexHoleCount (fun i => w (residue + modulus * i)) (rowLength residue)
  have hsum : (∑ residue ∈ Finset.range modulus, rowHoles residue) = holes := by
    change (∑ residue ∈ Finset.range modulus,
      indexHoleCount (fun i => w (residue + modulus * i))
        (residueLength length modulus residue)) = holes
    rw [← indexHoleCount_residues w length modulus hmodulus]
    exact hcount
  have hrowHoles (residue : ℕ) : rowHoles residue ≤ rowLength residue :=
    indexHoleCount_le_length _ _
  have hrowCap (residue : ℕ) (hr : residue < modulus) : rowHoles residue ≤ cap := by
    have hsingle : rowHoles residue ≤ ∑ r ∈ Finset.range modulus, rowHoles r :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr)
    omega
  have hscore : indexIntegerScore kind w length (modulus * gap) ≤
      ∑ residue ∈ Finset.range modulus, upper (rowLength residue) (rowHoles residue) := by
    apply residue_score_bound hmodulus hw
    intro residue hr
    exact hupper residue hr _ (hrowHoles residue) (hrowCap residue hr)
  have hfold := budget_fold_bound rowLength rowHoles
    (fun residue => upper (rowLength residue)) budget modulus cap
    (fun residue _ => hrowHoles residue) (by omega) hstep
  rw [hsum] at hfold
  exact hscore.trans hfold

end Erdos197Density.Rows

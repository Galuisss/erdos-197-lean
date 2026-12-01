import Erdos197Density.Rows

/-! Exact splitting of single-gap scores by their starting positions. -/

namespace Erdos197Density.Rows

open scoped BigOperators

def extend {n : ℕ} (w : Row n) (i : ℕ) : Option Bool :=
  if hi : i < n then w ⟨i, hi⟩ else none

@[simp] theorem extend_apply {n : ℕ} (w : Row n) (i : Fin n) : extend w i.val = w i := by
  simp [extend]

def indexScore (w : ℕ → Option Bool) (n q : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n - q), pairScore (w i) (w (i + q))

theorem score_eq_indexScore {n : ℕ} (w : Row n) (q : ℕ) :
    score w q = indexScore (extend w) n q := by
  unfold score indexScore
  apply Finset.sum_bij (fun p _ => p.1.val)
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hpbound := p.2.isLt
    exact Finset.mem_range.mpr (by omega)
  · intro p hp p' hp' he
    have hp₁ := (Finset.mem_filter.mp hp).2
    have hp₂ := (Finset.mem_filter.mp hp').2
    apply Prod.ext
    · exact Fin.ext he
    · apply Fin.ext
      omega
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    refine ⟨(⟨i, by omega⟩, ⟨i + q, by omega⟩), ?_, rfl⟩
    simp [pairs]
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    rw [hp', extend_apply, extend_apply]

theorem indexScore_split (w : ℕ → Option Bool) (q j l : ℕ) :
    indexScore w (q + j + l) q =
      indexScore w (q + j) q + indexScore (fun i => w (j + i)) (q + l) q := by
  have hn : q + j + l - q = j + l := by omega
  simp only [indexScore, hn, Nat.add_sub_cancel_left, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [Nat.add_assoc]

/-- A valid bound on each overlap row gives a valid bound on the whole row. -/
theorem indexScore_le_of_split (w : ℕ → Option Bool) (q j l left right : ℕ)
    (hleft : indexScore w (q + j) q ≤ left)
    (hright : indexScore (fun i => w (j + i)) (q + l) q ≤ right) :
    indexScore w (q + j + l) q ≤ left + right := by
  rw [indexScore_split]
  exact Nat.add_le_add hleft hright

def indexJointScore (w : ℕ → Option Bool) (n q : ℕ) : ℕ :=
  2 * indexScore w n q + 4 * indexScore w n (2 * q)

theorem jointScore_eq_indexJointScore {n : ℕ} (w : Row n) (q : ℕ) :
    jointScore w q = indexJointScore (extend w) n q := by
  simp only [jointScore, indexJointScore, score_eq_indexScore]

end Erdos197Density.Rows

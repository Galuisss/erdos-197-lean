import Erdos197Density.Rows.Checked

/-! Necessary parity orientations for complete-row prefix generation. -/

namespace Erdos197Density.Rows

def CompleteParityScreen {n : ℕ} (w : Fin n → Bool) : Prop :=
  ∃ orientation : Bool, ∀ p q : Fin n, p < q → Odd (q.val - p.val) →
    (q.val ≤ 2 * p.val ∨ 2 * q.val ≤ p.val + (n - 1)) → w p ≠ w q →
    (w p = orientation ↔ p.val % 2 = 0)

set_option synthInstance.maxSize 512 in
instance {n : ℕ} (w : Fin n → Bool) : Decidable (CompleteParityScreen w) := by
  unfold CompleteParityScreen
  infer_instance

theorem completeParityScreen_of_prefix {n : ℕ} {w : Fin n → Bool} {rank : ℕ → ℕ}
    (ha : Admissible (Set.Iio n) rank) (cut : ℕ)
    (hp : ∀ i : Fin n, w i = true ↔ rank i.val < cut) : CompleteParityScreen w := by
  refine ⟨decide (rank 0 < rank 1), ?_⟩
  intro p q hpq hodd href hmarks
  have hfull : Set.Icc 0 (n - 1) ⊆ Set.Iio n := by
    intro k hk
    have hn : 0 < n := by have := p.isLt; omega
    exact Set.mem_Iio.mpr (by have := hk.2; omega)
  obtain ⟨heven, hodd'⟩ := reflected_pair_orientation ha hfull hpq
    (by have := q.isLt; omega) hodd href
  have hp' := hp p
  have hq' := hp q
  rcases Nat.even_or_odd p.val with hparity | hparity
  · have hcomp := heven hparity
    have hmod := Nat.even_iff.mp hparity
    by_cases hdir : rank 0 < rank 1 <;>
      cases hwp : w p <;> cases hwq : w q <;> simp_all <;> omega
  · have hcomp := hodd' hparity
    have hmod := Nat.odd_iff.mp hparity
    by_cases hdir : rank 0 < rank 1 <;>
      cases hwp : w p <;> cases hwq : w q <;> simp_all <;> omega

theorem actual_completeParityScreen {S : Set ℕ} {rank : ℕ → ℕ}
    (ha : Admissible S rank) (cut base step n : ℕ) (hstep : 0 < step)
    (hfull : ∀ i : Fin n, base + step * i.val ∈ S) :
    CompleteParityScreen (fun i : Fin n => decide (rank (base + step * i.val) < cut)) := by
  have hrank : Admissible (Set.Iio n) (fun i => rank (base + step * i)) :=
    (ha.affine base step hstep).mono (fun i hi => hfull ⟨i, hi⟩)
  apply completeParityScreen_of_prefix hrank cut
  intro i
  simp

end Erdos197Density.Rows

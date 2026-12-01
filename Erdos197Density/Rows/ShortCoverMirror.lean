import Erdos197Density.Rows.ShortFixed
import Erdos197Density.Rows.ShortForestData

/-! Reflecting a short row transports a fixed-mask certificate to the reversed mask. -/

namespace Erdos197Density.Rows.ShortCover

open scoped BigOperators

private theorem pair_comm (a b : Option Bool) : pairScore a b = pairScore b a := by
  cases a <;> cases b <;> simp [pairScore, eq_comm]

private theorem reverse_gap (n q : ℕ) (w : ℕ → Option Bool) :
    indexScore (fun i => w (n-1-i)) n q = indexScore w n q := by
  unfold indexScore
  rw [← Finset.sum_range_reflect (fun i => pairScore (w i) (w (i+q))) (n-q)]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  dsimp
  rw [pair_comm]
  congr 2 <;> omega

theorem fixed_mirror {kind : ScoreKind} {n q u a b : ℕ}
    (h : ShortFixedSemanticBound kind n q u a)
    (mirror : ∀ i : Fin n, a.testBit i.val = b.testBit (n-1-i.val)) :
    ShortFixedSemanticBound kind n q u b := by
  intro marks rank cut ha hp
  let rev := fun i : ℕ => n-1-i
  have there (i : ℕ) (hi : i ∈ MaskPresent n a) : rev i ∈ MaskPresent n b := by
    refine ⟨by dsimp [rev]; have := hi.1; omega, ?_⟩
    exact (mirror ⟨i,hi.1⟩).symm.trans hi.2
  have har : Admissible (MaskPresent n a) (fun i => rank (rev i)) := by
    constructor
    · intro x hx y hy he
      have hr := ha.inj (there x hx) (there y hy) he
      have := hx.1
      have := hy.1
      dsimp [rev] at hr
      omega
    · intro x y z hx hy hz hxy he
      have hxn := hx.1
      have hyn := hy.1
      have hzn := hz.1
      exact (ha.mid _ _ _ (there z hz) (there y hy) (there x hx)
        (by dsimp [rev]; omega) (by dsimp [rev]; omega)).symm
  have hb := h (fun i => marks (rev i)) (fun i => rank (rev i)) cut har (by
    intro i hi
    have ht := there i ⟨i.isLt,hi⟩
    exact hp ⟨_,ht.1⟩ ht.2)
  have he := indexIntegerScore_congr kind (w := shortMaskRow a (fun i => marks (rev i)))
    (v := fun i => shortMaskRow b marks (rev i)) (length := n) (gap := q)
    (fun i hi => by simp [shortMaskRow, mirror ⟨i,hi⟩, rev])
  rw [he] at hb
  cases kind <;> simpa only [indexIntegerScore, indexJointScore, rev, reverse_gap] using hb

end Erdos197Density.Rows.ShortCover

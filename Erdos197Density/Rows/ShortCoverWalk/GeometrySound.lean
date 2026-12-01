import Erdos197Density.Rows.ShortForest

namespace Walk
open Erdos197Density Erdos197Density.Rows

/-- Three disjoint ways for a hole to miss an arithmetic progression. -/
def misses (p a b d : ℕ) : Prop :=
  p < a ∨ a + 2 * b * d < p ∨
    ∃ k, a + 2 * k * d < p ∧ p < a + 2 * (k+1) * d

theorem misses_sound {p a b d j : ℕ} (h : misses p a b d) (hj : j ≤ b) :
    a + 2 * j * d ≠ p := by
  have mono (u v : ℕ) (huv : u ≤ v) : 2*u*d ≤ 2*v*d :=
    Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 huv)
  rcases h with h | h | ⟨k, hl, hr⟩
  · omega
  · have := mono j b hj
    omega
  · by_cases hjk : j ≤ k
    · have := mono j k hjk
      omega
    · have := mono (k+1) j (by omega)
      omega

theorem gap_reflection {S : Set ℕ} {rank : ℕ → ℕ} (ha : Admissible S rank)
    {a b d i n : ℕ} {missing : List ℕ} (hb : Odd b) (hd : 0 < d) (hi : i ≤ b)
    (hfar : a + 2*b*d < n) (hcenter : a+b*d ∈ S)
    (hpresent : ∀ z < n, z ∉ missing → z ∈ S)
    (hholes : ∀ p ∈ missing, misses p a b d) (flip : Bool) :
    SameComparison rank
      (flipComparison flip (a+2*i*d, a+b*d)) (flipComparison flip (a, a+b*d)) := by
  apply SameComparison.flip _ flip
  apply sameComparison_reflection ha a b d i hb hd hcenter _ hi
  intro j hj
  have hz := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 hj)
  exact hpresent _ (by omega) (fun hm => misses_sound (hholes _ hm) hj rfl)

/-- A root occurrence resets the walk. Each other occurrence inherits the previous root. -/
theorem walk_sound {rank : ℕ → ℕ} {pair root : ℕ → Comparison} {count : ℕ}
    (start : 0 < count → pair 0 = root 0)
    (step : ∀ j, j+1 < count → pair (j+1) = root (j+1) ∨
      (root (j+1) = root j ∧ SameComparison rank (pair (j+1)) (pair j))) :
    ∀ j < count, SameComparison rank (pair j) (root j) := by
  intro j
  induction j with
  | zero =>
    intro h
    rw [start h]
    exact SameComparison.refl rank _
  | succ j ih =>
    intro h
    rcases step j h with eq | ⟨eq, link⟩
    · rw [eq]
      exact SameComparison.refl rank _
    · rw [eq]
      exact link.trans (ih (by omega))

end Walk

import Erdos197Density.AlphaTrim

namespace Erdos197Density

noncomputable section
open Classical

theorem alphaFullTrim_ranges {Y : Finset ℕ} {X B y f d : ℕ}
    (hB : 1 ≤ B) (hf : f < B) (hy : y = f + 3 * d)
    (hmem : y ∈ alphaFullTrim Y X B) :
    0 < d ∧ B ≤ f + d ∧ f + d ≤ X / 3 ∧
      1 ≤ f + 2 * d ∧ f + 2 * d ≤ X ∧ 3 * (f + 2 * d) < 2 * X := by
  have ht := (Finset.mem_filter.mp hmem).2
  omega

theorem alphaMiddleTrim_ranges {Y : Finset ℕ} {X B y f d : ℕ}
    (hB : 1 ≤ B) (hf : f < B) (hy : y = f + 3 * d)
    (hmem : y ∈ alphaMiddleTrim Y X B) :
    0 < d ∧ B ≤ f + d ∧ X / 6 ≤ f + d ∧ f + d ≤ X / 4 ∧
      X / 3 ≤ f + 2 * d ∧ f + 2 * d ≤ X / 2 ∧
      1 ≤ f + 4 * d ∧ f + 4 * d ≤ X ∧ 2 * X < 3 * (f + 4 * d) := by
  have ht := (Finset.mem_filter.mp hmem).2
  omega

/-- The full source trim removes at most nine anchor widths. -/
theorem alphaFullTrim_card_loss {Y : Finset ℕ} {X B : ℕ}
    (hY : Y ⊆ Finset.Icc 1 X) :
    Y.card ≤ (alphaFullTrim Y X B).card + 9 * B := by
  let L := Finset.range (6 * B)
  let U := Finset.Ioc (X - 3 * B) X
  have hcover : Y ⊆ alphaFullTrim Y X B ∪ L ∪ U := by
    intro y hy
    have hbounds := Finset.mem_Icc.mp (hY hy)
    simp only [Finset.mem_union, alphaFullTrim, Finset.mem_filter,
      L, U, Finset.mem_range, Finset.mem_Ioc, hy, true_and]
    omega
  have hc := Finset.card_le_card hcover
  have h₁ := Finset.card_union_le (alphaFullTrim Y X B) L
  have h₂ := Finset.card_union_le (alphaFullTrim Y X B ∪ L) U
  have hL : L.card = 6 * B := Finset.card_range _
  have hU : U.card ≤ 3 * B := by simp only [U, Nat.card_Ioc]; omega
  omega

/-- The middle source trim costs its two large tails and two narrow boundary strips. -/
theorem alphaMiddleTrim_card_loss {Y : Finset ℕ} {X B m r : ℕ}
    (hY : Y ⊆ Finset.Icc 1 X) (hclass : ∀ y ∈ Y, y % m = r % m) :
    Y.card ≤ (alphaMiddleTrim Y X B).card + (Y.filter (fun y => y ≤ X / 2)).card +
      ((Finset.Icc ((3 * X) / 4 + 1) X).filter (fun y => y % m = r % m)).card +
      (6 * B + 2) := by
  let A := Y.filter (fun y => y ≤ X / 2)
  let D := (Finset.Icc ((3 * X) / 4 + 1) X).filter (fun y => y % m = r % m)
  let L := Finset.Ioc (X / 2) (X / 2 + 3 * B + 2)
  let U := Finset.Ioc ((3 * X) / 4 - 3 * B) ((3 * X) / 4)
  have hcover : Y ⊆ alphaMiddleTrim Y X B ∪ A ∪ D ∪ L ∪ U := by
    intro y hy
    have hbounds := Finset.mem_Icc.mp (hY hy)
    have hresidue := hclass y hy
    simp only [Finset.mem_union, alphaMiddleTrim, Finset.mem_filter,
      A, D, L, U, Finset.mem_Icc, Finset.mem_Ioc, hy, true_and]
    omega
  have hc := Finset.card_le_card hcover
  have h₁ := Finset.card_union_le (alphaMiddleTrim Y X B) A
  have h₂ := Finset.card_union_le (alphaMiddleTrim Y X B ∪ A) D
  have h₃ := Finset.card_union_le (alphaMiddleTrim Y X B ∪ A ∪ D) L
  have h₄ := Finset.card_union_le (alphaMiddleTrim Y X B ∪ A ∪ D ∪ L) U
  have hL : L.card = 3 * B + 2 := by simp only [L, Nat.card_Ioc]; omega
  have hU : U.card ≤ 3 * B := by simp only [U, Nat.card_Ioc]; omega
  change Y.card ≤ (alphaMiddleTrim Y X B).card + A.card + D.card + (6 * B + 2)
  omega

end
end Erdos197Density

import Erdos197Density.AlphaAffineGeometry

namespace Erdos197Density

noncomputable section
open Classical

private theorem alpha_anchor_with_value {S : Set ℕ} {rank : ℕ → ℕ} {q B : ℕ}
    [NeZero (12 * q)] (anchor : Fin (12 * q) → ℕ)
    (hmem : ∀ s, anchor s ∈ S) (hmod : ∀ s, anchor s % (12 * q) = s.val)
    (hsmall : ∀ s, anchor s < B)
    (hbefore : ∀ s y, B ≤ y → y ∈ S → rank (anchor s) < rank y) (z : ZMod (12 * q)) :
    ∃ f ∈ S, (f : ZMod (12 * q)) = z ∧ f < B ∧
      ∀ y, B ≤ y → y ∈ S → rank f < rank y := by
  let s : Fin (12 * q) := ⟨z.val, ZMod.val_lt z⟩
  refine ⟨anchor s, hmem s, ?_, hsmall s, hbefore s⟩
  rw [← ZMod.natCast_mod (anchor s) (12 * q), hmod]
  exact ZMod.natCast_zmod_val z

theorem alpha_two_thirds_anchor {S : Set ℕ} {rank : ℕ → ℕ} {q B : ℕ} (hq : 0 < q)
    (anchor : Fin (12 * q) → ℕ) (hmem : ∀ s, anchor s ∈ S)
    (hmod : ∀ s, anchor s % (12 * q) = s.val) (hsmall : ∀ s, anchor s < B)
    (hbefore : ∀ s y, B ≤ y → y ∈ S → rank (anchor s) < rank y)
    (r : Fin (3 * q)) (t : Fin (2 * q)) :
    ∃ f ∈ S, f < B ∧ (∀ y, B ≤ y → y ∈ S → rank f < rank y) ∧
      f + 2 * r.val ≡ 3 * t.val [MOD 6 * q] := by
  letI : NeZero (12 * q) := ⟨by omega⟩
  let z : ZMod (12 * q) := 3 * (t.val : ZMod (12 * q)) - 2 * (r.val : ZMod (12 * q))
  obtain ⟨f, hfS, hf, hfB, hfbefore⟩ := alpha_anchor_with_value anchor hmem hmod hsmall hbefore z
  have hc : ((f + 2 * r.val : ℕ) : ZMod (12 * q)) = ((3 * t.val : ℕ) : ZMod (12 * q)) := by
    push_cast
    rw [hf]
    dsimp only [z]
    ring
  have hm := (ZMod.natCast_eq_natCast_iff (f + 2 * r.val) (3 * t.val) (12 * q)).mp hc
  refine ⟨f, hfS, hfB, hfbefore, ?_⟩
  apply Nat.ModEq.of_mul_left 2
  convert hm using 1 <;> ring

theorem alpha_four_thirds_anchor {S : Set ℕ} {rank : ℕ → ℕ} {q B : ℕ} (hq : 0 < q)
    (anchor : Fin (12 * q) → ℕ) (hmem : ∀ s, anchor s ∈ S)
    (hmod : ∀ s, anchor s % (12 * q) = s.val) (hsmall : ∀ s, anchor s < B)
    (hbefore : ∀ s y, B ≤ y → y ∈ S → rank (anchor s) < rank y)
    (r : Fin (3 * q)) (t : Fin (4 * q)) :
    ∃ f ∈ S, f < B ∧ (∀ y, B ≤ y → y ∈ S → rank f < rank y) ∧
      f + 3 * t.val ≡ 4 * r.val [MOD 12 * q] := by
  letI : NeZero (12 * q) := ⟨by omega⟩
  let z : ZMod (12 * q) := 4 * (r.val : ZMod (12 * q)) - 3 * (t.val : ZMod (12 * q))
  obtain ⟨f, hfS, hf, hfB, hfbefore⟩ := alpha_anchor_with_value anchor hmem hmod hsmall hbefore z
  have hc : ((f + 3 * t.val : ℕ) : ZMod (12 * q)) = ((4 * r.val : ℕ) : ZMod (12 * q)) := by
    push_cast
    rw [hf]
    dsimp only [z]
    ring
  exact ⟨f, hfS, hfB, hfbefore,
    (ZMod.natCast_eq_natCast_iff (f + 3 * t.val) (4 * r.val) (12 * q)).mp hc⟩

theorem alpha_half_reflection_anchor {S : Set ℕ} {rank : ℕ → ℕ} {q B : ℕ} (hq : 0 < q)
    (anchor : Fin (12 * q) → ℕ) (hmem : ∀ s, anchor s ∈ S)
    (hmod : ∀ s, anchor s % (12 * q) = s.val) (hsmall : ∀ s, anchor s < B)
    (hbefore : ∀ s y, B ≤ y → y ∈ S → rank (anchor s) < rank y)
    (r : Fin (3 * q)) (t : Fin (6 * q)) :
    ∃ f ∈ S, f < B ∧ (∀ y, B ≤ y → y ∈ S → rank f < rank y) ∧
      f + t.val ≡ 2 * r.val [MOD 6 * q] := by
  letI : NeZero (12 * q) := ⟨by omega⟩
  let z : ZMod (12 * q) := 2 * (r.val : ZMod (12 * q)) - (t.val : ZMod (12 * q))
  obtain ⟨f, hfS, hf, hfB, hfbefore⟩ := alpha_anchor_with_value anchor hmem hmod hsmall hbefore z
  have hc : ((f + t.val : ℕ) : ZMod (12 * q)) = ((2 * r.val : ℕ) : ZMod (12 * q)) := by
    push_cast
    rw [hf]
    dsimp only [z]
    ring
  have hm := (ZMod.natCast_eq_natCast_iff (f + t.val) (2 * r.val) (12 * q)).mp hc
  refine ⟨f, hfS, hfB, hfbefore, ?_⟩
  apply Nat.ModEq.of_mul_left 2
  convert hm using 1 <;> ring

end
end Erdos197Density

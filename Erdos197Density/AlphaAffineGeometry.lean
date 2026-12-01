import Erdos197Density.AlphaReflection

namespace Erdos197Density

/-- Source points in one class modulo `3q` have steps in one class modulo `q`. -/
theorem third_source_steps_congruent {f d e r q : ℕ}
    (hd : f + 3 * d ≡ r [MOD 3 * q]) (he : f + 3 * e ≡ r [MOD 3 * q]) :
    d ≡ e [MOD q] :=
  Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
    (Nat.ModEq.add_left_cancel' f (hd.trans he.symm))

theorem two_thirds_target_modEq {f d r t q : ℕ}
    (hsource : f + 3 * d ≡ r [MOD 3 * q])
    (hanchor : f + 2 * r ≡ 3 * t [MOD 6 * q]) :
    f + 2 * d ≡ t [MOD 2 * q] := by
  have hs : 2 * (f + 3 * d) + f ≡ 2 * r + f [MOD 6 * q] := by
    convert (hsource.mul_left' 2).add_right f using 1 <;> ring
  have ha : 2 * r + f ≡ 3 * t [MOD 6 * q] := by simpa only [Nat.add_comm] using hanchor
  apply Nat.ModEq.mul_left_cancel' (c := 3) (m := 2 * q) (by decide)
  convert hs.trans ha using 1 <;> ring

theorem four_thirds_target_modEq {f d r t q : ℕ}
    (hsource : f + 3 * d ≡ r [MOD 3 * q])
    (hanchor : f + 3 * t ≡ 4 * r [MOD 12 * q]) :
    f + 4 * d ≡ t [MOD 4 * q] := by
  have hs : 4 * (f + 3 * d) ≡ 4 * r [MOD 12 * q] := by
    convert hsource.mul_left' 4 using 1 <;> ring
  have hh : f + 3 * (f + 4 * d) ≡ f + 3 * t [MOD 12 * q] := by
    convert hs.trans hanchor.symm using 1 <;> ring
  apply Nat.ModEq.mul_left_cancel' (c := 3) (m := 4 * q) (by decide)
  convert Nat.ModEq.add_left_cancel' f hh using 1 <;> ring

theorem two_thirds_anchor_mod_three {f r t q : ℕ}
    (hanchor : f + 2 * r ≡ 3 * t [MOD 6 * q]) : f ≡ r [MOD 3] := by
  have hh : f + 2 * r ≡ 3 * t [MOD 3] := by
    apply Nat.ModEq.of_mul_left (2 * q)
    convert hanchor using 1 <;> ring
  have heq : f + 3 * r ≡ 3 * t + r [MOD 3] := by
    convert hh.add_right r using 1 <;> ring
  simpa [Nat.ModEq, Nat.add_mod] using heq

theorem four_thirds_anchor_mod_three {f r t q : ℕ}
    (hanchor : f + 3 * t ≡ 4 * r [MOD 12 * q]) : f ≡ r [MOD 3] := by
  have hh : f + 3 * t ≡ 4 * r [MOD 3] := by
    apply Nat.ModEq.of_mul_left (4 * q)
    convert hanchor using 1 <;> ring
  rw [show 4 * r = r + 3 * r by ring] at hh
  simpa [Nat.ModEq, Nat.add_mod] using hh

noncomputable section
open Classical

/-- Replacing a source by its step in an anchored three-step progression preserves its count. -/
theorem third_source_steps_card (Y : Finset ℕ) {f : ℕ}
    (hpositive : ∀ y ∈ Y, f < y) (hcongruent : ∀ y ∈ Y, y ≡ f [MOD 3]) :
    (Y.image (fun y => (y - f) / 3)).card = Y.card ∧
      ∀ d ∈ Y.image (fun y => (y - f) / 3), 0 < d ∧ f + 3 * d ∈ Y := by
  have hrep : ∀ y ∈ Y, f + 3 * ((y - f) / 3) = y := by
    intro y hy
    have hfy := hpositive y hy
    have hdvd : 3 ∣ y - f := (Nat.modEq_iff_dvd' hfy.le).mp (hcongruent y hy).symm
    have hh := Nat.div_add_mod (y - f) 3
    rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero] at hh
    omega
  constructor
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    dsimp only at hxy
    have hx' := hrep x hx
    have hy' := hrep y hy
    omega
  · intro d hd
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
    have hyrep := hrep y hy
    have hypos := hpositive y hy
    exact ⟨by omega, by simpa only [hyrep] using hy⟩

end
end Erdos197Density

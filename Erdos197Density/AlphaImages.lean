import Erdos197Density.AlphaTargetCounts
import Erdos197Density.ResidueRefinement

namespace Erdos197Density

noncomputable section
open Classical

private theorem prefix_hole_card_eq (S : Set ℕ) (rank : ℕ → ℕ) (cut : ℕ) (I : Finset ℕ) :
    (I.filter (· ∈ rankPrefix S rank cut)).card + (I.filter (· ∉ S)).card =
      (I.filter (fun n => n ∈ rankPrefix S rank cut ∨ n ∉ S)).card := by
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro n hn hm
  exact (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hn).2.1

private theorem lower_target_card_refinement (P : ℕ → Prop) [DecidablePred P] (X : ℕ)
    {q m r : ℕ} (hq : 0 < q) (hm : 0 < m) (hr : r < q) :
    ((alphaLowerTargets X q r).filter P).card =
      ∑ j : Fin m, ((alphaLowerTargets X (m * q) (r + q * j.val)).filter P).card := by
  have hh := residue_filter_card_refinement
    ((Finset.Icc 1 X).filter (fun n => 3 * n < 2 * X ∧ P n)) hq hm hr
  simpa only [alphaLowerTargets, Finset.filter_filter, and_assoc, and_comm, and_left_comm,
    Nat.mul_comm q m] using hh

private theorem upper_target_card_refinement (P : ℕ → Prop) [DecidablePred P] (X : ℕ)
    {q m r : ℕ} (hq : 0 < q) (hm : 0 < m) (hr : r < q) :
    ((alphaUpperTargets X q r).filter P).card =
      ∑ j : Fin m, ((alphaUpperTargets X (m * q) (r + q * j.val)).filter P).card := by
  have hh := residue_filter_card_refinement
    ((Finset.Icc 1 X).filter (fun n => 2 * X < 3 * n ∧ P n)) hq hm hr
  simpa only [alphaUpperTargets, Finset.filter_filter, and_assoc, and_comm, and_left_comm,
    Nat.mul_comm q m] using hh

private theorem whole_target_card_refinement (P : ℕ → Prop) [DecidablePred P] (X : ℕ)
    {q m r : ℕ} (hq : 0 < q) (hm : 0 < m) (hr : r < q) :
    (((Finset.Icc 1 X).filter (fun n => n % q = r)).filter P).card =
      ∑ j : Fin m,
        (((Finset.Icc 1 X).filter (fun n => n % (m * q) = r + q * j.val)).filter P).card := by
  have hh := residue_filter_card_refinement ((Finset.Icc 1 X).filter P) hq hm hr
  simpa only [Finset.filter_comm, Nat.mul_comm q m] using hh

private theorem scaled_card_le {a b c q X : ℕ} (h : a ≤ b + c) :
    (q : ℝ) * a / X ≤ (q : ℝ) * b / X + (q : ℝ) * c / X := by
  have hr : (a : ℝ) ≤ b + c := by exact_mod_cast h
  have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ (q : ℝ) / X by positivity)
  convert hm using 1 <;> ring

private theorem normalized_card_sum_le {q X m a total : ℕ} {b : Fin m → ℕ} {e : ℝ}
    (hcard : total = ∑ j, b j)
    (h : ∀ j, (q : ℝ) * a / X ≤ (q : ℝ) * b j / X + e) :
    (m : ℝ) * ((q : ℝ) * a / X) ≤ (q : ℝ) * total / X + (m : ℝ) * e := by
  have hc : (total : ℝ) = ∑ j, (b j : ℝ) := by exact_mod_cast hcard
  calc
    (m : ℝ) * ((q : ℝ) * a / X) = ∑ _j : Fin m, (q : ℝ) * a / X := by simp
    _ ≤ ∑ j : Fin m, ((q : ℝ) * b j / X + e) := Finset.sum_le_sum (fun j _ => h j)
    _ = (q : ℝ) * total / X + (m : ℝ) * e := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← hc]
      simp

/-- The two lower target lifts aggregate to one coarse class. -/
theorem Admissible.alpha_lower_image_mass_le {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) {cut X B q : ℕ} (hq : 0 < q) (hB : 1 ≤ B)
    (anchor : Fin (12 * q) → ℕ) (hmem : ∀ s, anchor s ∈ S)
    (hmod : ∀ s, anchor s % (12 * q) = s.val) (hsmall : ∀ s, anchor s < B)
    (hbefore : ∀ s y, B ≤ y → y ∈ S → rank (anchor s) < rank y)
    (Y : Finset ℕ) (hprefix : ∀ y ∈ Y, y ∈ rankPrefix S rank cut)
    (r : Fin (3 * q)) (hclass : ∀ y ∈ Y, y ≡ r.val [MOD 3 * q])
    {hc : ℝ} (hholes : ∀ j : Fin q,
      (q : ℝ) * (intervalResidueCount Sᶜ 1 (X / 3) q j : ℝ) / X ≤ hc) :
    ∀ s : Fin q,
      2 * ((q : ℝ) * (alphaFullTrim Y X B).card / X) ≤
        (q : ℝ) * (((alphaLowerTargets X q s).filter
          (fun n => n ∈ rankPrefix S rank cut ∨ n ∉ S)).card : ℝ) / X + 2 * hc := by
  intro s
  let P := fun n => n ∈ rankPrefix S rank cut ∨ n ∉ S
  have hfine : ∀ j : Fin 2,
      (q : ℝ) * (alphaFullTrim Y X B).card / X ≤
        (q : ℝ) * (((alphaLowerTargets X (2 * q) (s.val + q * j.val)).filter P).card : ℝ) / X + hc := by
    intro j
    let t : Fin (2 * q) := ⟨s.val + q * j.val, by nlinarith [s.isLt, j.isLt]⟩
    obtain ⟨f, hfS, hfB, hfBefore, hfAnchor⟩ :=
      alpha_two_thirds_anchor hq anchor hmem hmod hsmall hbefore r t
    obtain ⟨c, hcount⟩ := h.alpha_two_thirds_class_card_le hq hB hfS hfB hfBefore Y hprefix r hclass t hfAnchor
    rw [prefix_hole_card_eq] at hcount
    have hs := scaled_card_le (q := q) (X := X) hcount
    have hb := hholes c
    dsimp only [P, t] at hs ⊢
    exact hs.trans (add_le_add_right hb _)
  have href := lower_target_card_refinement P X (m := 2) hq (by decide) s.isLt
  exact normalized_card_sum_le href hfine

/-- Four upper lifts carry four first-companion and two second-companion budgets. -/
theorem Admissible.alpha_upper_image_mass_le {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) {cut X B q : ℕ} (hq : 0 < q) (hB : 1 ≤ B)
    (anchor : Fin (12 * q) → ℕ) (hmem : ∀ s, anchor s ∈ S)
    (hmod : ∀ s, anchor s % (12 * q) = s.val) (hsmall : ∀ s, anchor s < B)
    (hbefore : ∀ s y, B ≤ y → y ∈ S → rank (anchor s) < rank y)
    (Y : Finset ℕ) (hprefix : ∀ y ∈ Y, y ∈ rankPrefix S rank cut)
    (r : Fin (3 * q)) (hclass : ∀ y ∈ Y, y ≡ r.val [MOD 3 * q])
    {h₁ h₂ : ℝ} (hholes₁ : ∀ j : Fin q,
      (q : ℝ) * (intervalResidueCount Sᶜ (X / 6) (X / 4) q j : ℝ) / X ≤ h₁)
    (hholes₂ : ∀ j : Fin (2 * q),
      ((2 * q : ℕ) : ℝ) * (intervalResidueCount Sᶜ (X / 3) (X / 2) (2 * q) j : ℝ) / X ≤ h₂) :
    ∀ s : Fin q,
      4 * ((q : ℝ) * (alphaMiddleTrim Y X B).card / X) ≤
        (q : ℝ) * (((alphaUpperTargets X q s).filter
          (fun n => n ∈ rankPrefix S rank cut ∨ n ∉ S)).card : ℝ) / X + 4 * h₁ + 2 * h₂ := by
  intro s
  let P := fun n => n ∈ rankPrefix S rank cut ∨ n ∉ S
  have hfine : ∀ j : Fin 4,
      (q : ℝ) * (alphaMiddleTrim Y X B).card / X ≤
        (q : ℝ) * (((alphaUpperTargets X (4 * q) (s.val + q * j.val)).filter P).card : ℝ) / X +
          (h₁ + h₂ / 2) := by
    intro j
    let t : Fin (4 * q) := ⟨s.val + q * j.val, by nlinarith [s.isLt, j.isLt]⟩
    obtain ⟨f, hfS, hfB, hfBefore, hfAnchor⟩ :=
      alpha_four_thirds_anchor hq anchor hmem hmod hsmall hbefore r t
    obtain ⟨c₁, c₂, hcount⟩ :=
      h.alpha_four_thirds_class_card_le hq hB hfS hfB hfBefore Y hprefix r hclass t hfAnchor
    rw [prefix_hole_card_eq] at hcount
    have hs := scaled_card_le (q := q) (X := X)
      (show (alphaMiddleTrim Y X B).card ≤
        ((alphaUpperTargets X (4 * q) t).filter P).card +
          (intervalResidueCount Sᶜ (X / 6) (X / 4) q c₁ +
            intervalResidueCount Sᶜ (X / 3) (X / 2) (2 * q) c₂) by simpa only [Nat.add_assoc] using hcount)
    rw [Nat.cast_add, mul_add, add_div] at hs
    have hb₁ := hholes₁ c₁
    have hb₂ := hholes₂ c₂
    push_cast at hb₂
    have hb₂' : (q : ℝ) * (intervalResidueCount Sᶜ (X / 3) (X / 2) (2 * q) c₂ : ℝ) / X ≤ h₂ / 2 := by
      have hm := mul_le_mul_of_nonneg_left hb₂ (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      convert hm using 1 <;> ring
    dsimp only [P, t] at hs ⊢
    exact hs.trans (add_le_add_right (add_le_add hb₁ hb₂') _)
  have href := upper_target_card_refinement P X (m := 4) hq (by decide) s.isLt
  have hs := normalized_card_sum_le href hfine
  dsimp only [P] at hs
  convert hs using 1; ring


/-- Six reflected fine classes cover every coarse target class without companion charges. -/
theorem Admissible.alpha_half_image_mass_le {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) {cut X B q : ℕ} (hq : 0 < q) (hB : 1 ≤ B)
    (anchor : Fin (12 * q) → ℕ) (hmem : ∀ s, anchor s ∈ S)
    (hmod : ∀ s, anchor s % (12 * q) = s.val) (hsmall : ∀ s, anchor s < B)
    (hbefore : ∀ s y, B ≤ y → y ∈ S → rank (anchor s) < rank y)
    (Y : Finset ℕ) (hhalf : Y ⊆ Finset.Icc 1 (X / 2))
    (hprefix : ∀ y ∈ Y, y ∈ rankPrefix S rank cut)
    (r : Fin (3 * q)) (hclass : ∀ y ∈ Y, y ≡ r.val [MOD 3 * q]) :
    ∀ s : Fin q,
      6 * ((q : ℝ) * (alphaFullTrim Y X B).card / X) ≤
        (q : ℝ) * ((((Finset.Icc 1 X).filter (fun n => n % q = s.val)).filter
          (fun n => n ∈ rankPrefix S rank cut ∨ n ∉ S)).card : ℝ) / X := by
  intro s
  let P := fun n => n ∈ rankPrefix S rank cut ∨ n ∉ S
  have hfine : ∀ j : Fin 6,
      (q : ℝ) * (alphaFullTrim Y X B).card / X ≤
        (q : ℝ) * ((((Finset.Icc 1 X).filter
          (fun n => n % (6 * q) = s.val + q * j.val)).filter P).card : ℝ) / X + 0 := by
    intro j
    let t : Fin (6 * q) := ⟨s.val + q * j.val, by nlinarith [s.isLt, j.isLt]⟩
    obtain ⟨f, hfS, hfB, hfBefore, hfAnchor⟩ :=
      alpha_half_reflection_anchor hq anchor hmem hmod hsmall hbefore r t
    let A := alphaFullTrim Y X B
    let Z := (Finset.Icc 1 X).filter (fun n => n % (6 * q) = t.val)
    have hsub : A ⊆ Y := Finset.filter_subset _ _
    have hb : ∀ y ∈ A, f < y ∧ rank f < rank y := by
      intro y hy
      have ht := (Finset.mem_filter.mp hy).2
      exact ⟨by omega, hfBefore y (by omega) (hprefix y (hsub hy)).1⟩
    have hi : ∀ y ∈ A, 2 * y - f ∈ Z := by
      intro y hy
      have hyHalf := Finset.mem_Icc.mp (hhalf (hsub hy))
      have hfy := (hb y hy).1
      have hs : 2 * y ≡ 2 * r.val [MOD 6 * q] := by
        convert (hclass y (hsub hy)).mul_left' 2 using 1 <;> ring
      have hc : f + (2 * y - f) ≡ f + t.val [MOD 6 * q] := by
        rw [show f + (2 * y - f) = 2 * y by omega]
        exact hs.trans hfAnchor.symm
      have hm : (2 * y - f) % (6 * q) = t.val := by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt t.isLt] using Nat.ModEq.add_left_cancel' f hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm⟩
    have hc := h.reflection_card_le hfS A Z (fun y hy => hprefix y (hsub hy)) hb hi
    rw [prefix_hole_card_eq] at hc
    have hs := scaled_card_le (q := q) (X := X) (c := 0) (by simpa only [Nat.add_zero] using hc)
    simpa only [A, Z, P, t, Nat.cast_zero, mul_zero, zero_div, add_zero] using hs
  have href := whole_target_card_refinement P X (m := 6) hq (by decide) s.isLt
  have hs := normalized_card_sum_le href hfine
  dsimp only [P] at hs
  simpa only [Nat.cast_ofNat, mul_zero, add_zero] using hs

/-- The two strict target ranges are disjoint subsets of the whole class. -/
theorem alpha_target_card_add_le (P : ℕ → Prop) [DecidablePred P] (X q s : ℕ) :
    ((alphaLowerTargets X q s).filter P).card + ((alphaUpperTargets X q s).filter P).card ≤
      (((Finset.Icc 1 X).filter (fun n => n % q = s)).filter P).card := by
  let L := (alphaLowerTargets X q s).filter P
  let U := (alphaUpperTargets X q s).filter P
  let W := ((Finset.Icc 1 X).filter (fun n => n % q = s)).filter P
  have hsub : L ∪ U ⊆ W := by
    intro n hn
    simp only [L, U, W, alphaLowerTargets, alphaUpperTargets, Finset.mem_union,
      Finset.mem_filter] at hn ⊢
    tauto
  have hdisj : Disjoint L U := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    simp only [L, U, alphaLowerTargets, alphaUpperTargets, Finset.mem_filter] at hn hm
    omega
  calc
    L.card + U.card = (L ∪ U).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ W.card := Finset.card_le_card hsub

theorem alpha_target_mass_add_le (P : ℕ → Prop) [DecidablePred P] (X q s : ℕ) :
    (q : ℝ) * (((alphaLowerTargets X q s).filter P).card : ℝ) / X +
      (q : ℝ) * (((alphaUpperTargets X q s).filter P).card : ℝ) / X ≤
      (q : ℝ) * ((((Finset.Icc 1 X).filter (fun n => n % q = s)).filter P).card : ℝ) / X := by
  have hc : (((alphaLowerTargets X q s).filter P).card : ℝ) +
      ((alphaUpperTargets X q s).filter P).card ≤
      (((Finset.Icc 1 X).filter (fun n => n % q = s)).filter P).card := by
    exact_mod_cast alpha_target_card_add_le P X q s
  have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ (q : ℝ) / X by positivity)
  convert hm using 1 <;> ring

end
end Erdos197Density

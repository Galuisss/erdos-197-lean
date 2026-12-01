import Erdos197Density.AlphaAnchors
import Erdos197Density.AlphaRanges
import Erdos197Density.ResidueAsymptotics

namespace Erdos197Density

noncomputable section
open Classical

private theorem third_companion_classes (D : Finset ℕ) {f r q : ℕ} (hq : 0 < q)
    (hclass : ∀ d ∈ D, f + 3 * d ≡ r [MOD 3 * q]) :
    ∃ s : Fin q, ∃ t : Fin (2 * q), ∀ d ∈ D,
      (f + d) % q = s.val ∧ (f + 2 * d) % (2 * q) = t.val := by
  by_cases hD : D.Nonempty
  · obtain ⟨d₀, hd₀⟩ := hD
    refine ⟨⟨(f + d₀) % q, Nat.mod_lt _ hq⟩,
      ⟨(f + 2 * d₀) % (2 * q), Nat.mod_lt _ (by omega)⟩, ?_⟩
    intro d hd
    have hh := third_source_steps_congruent (hclass d hd) (hclass d₀ hd₀)
    exact ⟨hh.add_left f, (hh.mul_left' 2).add_left f⟩
  · refine ⟨⟨0, hq⟩, ⟨0, by omega⟩, ?_⟩
    intro d hd
    exact False.elim (hD ⟨d, hd⟩)

private theorem holes_filter_card (S : Set ℕ) (a b q r : ℕ) (hr : r < q) :
    ((((Finset.Icc (max 1 a) b).filter (fun n => n % q = r)).filter (· ∉ S))).card =
      intervalResidueCount Sᶜ a b q r := by
  unfold intervalResidueCount intervalCount
  congr 1
  ext n
  simp only [Finset.mem_filter, Set.mem_ofPred_eq, Set.mem_compl_iff, Nat.mod_eq_of_lt hr]
  tauto

/-- Every fine target class receives the first image, with one companion-hole charge. -/
theorem Admissible.alpha_two_thirds_class_card_le {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) {f cut X B q : ℕ} (hq : 0 < q) (hB : 1 ≤ B)
    (hfS : f ∈ S) (hfB : f < B)
    (hbefore : ∀ y, B ≤ y → y ∈ S → rank f < rank y)
    (Y : Finset ℕ) (hprefix : ∀ y ∈ Y, y ∈ rankPrefix S rank cut)
    (r : Fin (3 * q)) (hclass : ∀ y ∈ Y, y ≡ r.val [MOD 3 * q])
    (t : Fin (2 * q)) (hanchor : f + 2 * r.val ≡ 3 * t.val [MOD 6 * q]) :
    ∃ s : Fin q, (alphaFullTrim Y X B).card ≤
      ((alphaLowerTargets X (2 * q) t).filter (· ∈ rankPrefix S rank cut)).card +
      ((alphaLowerTargets X (2 * q) t).filter (· ∉ S)).card +
        intervalResidueCount Sᶜ 1 (X / 3) q s := by
  let A := alphaFullTrim Y X B
  have hsub : A ⊆ Y := Finset.filter_subset _ _
  have hpos : ∀ y ∈ A, f < y := by
    intro y hy
    have hh := (Finset.mem_filter.mp hy).2
    omega
  have hcongr : ∀ y ∈ A, y ≡ f [MOD 3] := by
    intro y hy
    have hy3 : y ≡ r.val [MOD 3] := by
      apply Nat.ModEq.of_mul_left q
      convert hclass y (hsub hy) using 1 <;> ring
    exact hy3.trans (two_thirds_anchor_mod_three hanchor).symm
  have hsteps := third_source_steps_card A hpos hcongr
  let D := A.image (fun y => (y - f) / 3)
  have hDcard : D.card = A.card := hsteps.1
  have hD : ∀ d ∈ D, 0 < d ∧ f + 3 * d ∈ A := hsteps.2
  have hDclass : ∀ d ∈ D, f + 3 * d ≡ r.val [MOD 3 * q] :=
    fun d hd => hclass _ (hsub (hD d hd).2)
  obtain ⟨s, _, hcompanions⟩ := third_companion_classes D hq hDclass
  let Z := alphaLowerTargets X (2 * q) t.val
  let C := (Finset.Icc 1 (X / 3)).filter (fun n => n % q = s.val)
  have hc := h.four_term_source_card_le hfS D Z C
    (fun d hd => (hD d hd).1) (fun d hd => hprefix _ (hsub (hD d hd).2))
    (fun d hd hdS => hbefore _ (alphaFullTrim_ranges hB hfB rfl (hD d hd).2).2.1 hdS)
    (by
      intro d hd
      obtain ⟨_, _, _, hlo, hhi, hsplit⟩ := alphaFullTrim_ranges hB hfB rfl (hD d hd).2
      have hm : (f + 2 * d) % (2 * q) = t.val := by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt t.isLt] using two_thirds_target_modEq (hDclass d hd) hanchor
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hsplit, hm⟩)
    (by
      intro d hd
      have hg := alphaFullTrim_ranges hB hfB rfl (hD d hd).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hB.trans hg.2.1, hg.2.2.1⟩, (hcompanions d hd).1⟩)
  rw [hDcard] at hc
  refine ⟨s, ?_⟩
  have hC : (C.filter (· ∉ S)).card = intervalResidueCount Sᶜ 1 (X / 3) q s := by
    simpa only [C, max_self] using holes_filter_card S 1 (X / 3) q s s.isLt
  rw [hC] at hc
  exact hc

/-- Every fine upper target class receives the second image, with its two companion charges. -/
theorem Admissible.alpha_four_thirds_class_card_le {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) {f cut X B q : ℕ} (hq : 0 < q) (hB : 1 ≤ B)
    (hfS : f ∈ S) (hfB : f < B)
    (hbefore : ∀ y, B ≤ y → y ∈ S → rank f < rank y)
    (Y : Finset ℕ) (hprefix : ∀ y ∈ Y, y ∈ rankPrefix S rank cut)
    (r : Fin (3 * q)) (hclass : ∀ y ∈ Y, y ≡ r.val [MOD 3 * q])
    (t : Fin (4 * q)) (hanchor : f + 3 * t.val ≡ 4 * r.val [MOD 12 * q]) :
    ∃ s₁ : Fin q, ∃ s₂ : Fin (2 * q), (alphaMiddleTrim Y X B).card ≤
      ((alphaUpperTargets X (4 * q) t).filter (· ∈ rankPrefix S rank cut)).card +
      ((alphaUpperTargets X (4 * q) t).filter (· ∉ S)).card +
        intervalResidueCount Sᶜ (X / 6) (X / 4) q s₁ +
        intervalResidueCount Sᶜ (X / 3) (X / 2) (2 * q) s₂ := by
  let A := alphaMiddleTrim Y X B
  have hsub : A ⊆ Y := Finset.filter_subset _ _
  have hpos : ∀ y ∈ A, f < y := by
    intro y hy
    have hh := (Finset.mem_filter.mp hy).2
    omega
  have hcongr : ∀ y ∈ A, y ≡ f [MOD 3] := by
    intro y hy
    have hy3 : y ≡ r.val [MOD 3] := by
      apply Nat.ModEq.of_mul_left q
      convert hclass y (hsub hy) using 1 <;> ring
    exact hy3.trans (four_thirds_anchor_mod_three hanchor).symm
  have hsteps := third_source_steps_card A hpos hcongr
  let D := A.image (fun y => (y - f) / 3)
  have hDcard : D.card = A.card := hsteps.1
  have hD : ∀ d ∈ D, 0 < d ∧ f + 3 * d ∈ A := hsteps.2
  have hDclass : ∀ d ∈ D, f + 3 * d ≡ r.val [MOD 3 * q] :=
    fun d hd => hclass _ (hsub (hD d hd).2)
  obtain ⟨s₁, s₂, hcompanions⟩ := third_companion_classes D hq hDclass
  let Z := alphaUpperTargets X (4 * q) t.val
  let C₁ := (Finset.Icc (max 1 (X / 6)) (X / 4)).filter (fun n => n % q = s₁.val)
  let C₂ := (Finset.Icc (max 1 (X / 3)) (X / 2)).filter (fun n => n % (2 * q) = s₂.val)
  have hc := h.five_term_source_card_le hfS D Z C₁ C₂
    (fun d hd => (hD d hd).1) (fun d hd => hprefix _ (hsub (hD d hd).2))
    (fun d hd hdS => hbefore _ (alphaMiddleTrim_ranges hB hfB rfl (hD d hd).2).2.1 hdS)
    (by
      intro d hd
      obtain ⟨_, _, _, _, _, _, hlo, hhi, hsplit⟩ := alphaMiddleTrim_ranges hB hfB rfl (hD d hd).2
      have hm : (f + 4 * d) % (4 * q) = t.val := by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt t.isLt] using four_thirds_target_modEq (hDclass d hd) hanchor
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hsplit, hm⟩)
    (by
      intro d hd
      obtain ⟨_, hbB, hlo, hhi, _, _, _, _, _⟩ := alphaMiddleTrim_ranges hB hfB rfl (hD d hd).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨max_le (hB.trans hbB) hlo, hhi⟩, (hcompanions d hd).1⟩)
    (by
      intro d hd
      obtain ⟨hpos, _, _, _, hlo, hhi, _, _, _⟩ := alphaMiddleTrim_ranges hB hfB rfl (hD d hd).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨max_le (by omega) hlo, hhi⟩, (hcompanions d hd).2⟩)
  rw [hDcard] at hc
  refine ⟨s₁, s₂, ?_⟩
  have hC₁ : (C₁.filter (· ∉ S)).card = intervalResidueCount Sᶜ (X / 6) (X / 4) q s₁ :=
    holes_filter_card S _ _ _ _ s₁.isLt
  have hC₂ : (C₂.filter (· ∉ S)).card = intervalResidueCount Sᶜ (X / 3) (X / 2) (2 * q) s₂ :=
    holes_filter_card S _ _ _ _ s₂.isLt
  rw [hC₁, hC₂] at hc
  exact hc

end
end Erdos197Density

import Erdos197Density.NumericReflection

namespace Erdos197Density

/-- Alternating adjacent comparisons on four terms force the two-thirds target before its source. -/
theorem Admissible.four_term_target_before {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) {f d : ℕ} (hd : 0 < d)
    (h₀ : f ∈ S) (h₁ : f + d ∈ S) (h₂ : f + 2 * d ∈ S) (h₃ : f + 3 * d ∈ S)
    (hanchor : rank f < rank (f + d)) : rank (f + 2 * d) < rank (f + 3 * d) := by
  have hm₁ := h.mid f (f + d) (f + 2 * d) h₀ h₁ h₂ (by omega) (by omega)
  have hm₂ := h.mid (f + d) (f + 2 * d) (f + 3 * d) h₁ h₂ h₃ (by omega) (by omega)
  have hne : rank (f + 2 * d) ≠ rank (f + d) := by
    intro heq
    have hh := h.inj h₂ h₁ heq
    omega
  omega

/-- The fifth term is forced before the fourth by the same old anchor. -/
theorem Admissible.five_term_targets_before {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) {f d : ℕ} (hd : 0 < d)
    (h₀ : f ∈ S) (h₁ : f + d ∈ S) (h₂ : f + 2 * d ∈ S)
    (h₃ : f + 3 * d ∈ S) (h₄ : f + 4 * d ∈ S)
    (hanchor : rank f < rank (f + d)) :
    rank (f + 2 * d) < rank (f + 3 * d) ∧ rank (f + 4 * d) < rank (f + 3 * d) := by
  have hfirst := h.four_term_target_before hd h₀ h₁ h₂ h₃ hanchor
  have hm := h.mid (f + 2 * d) (f + 3 * d) (f + 4 * d) h₂ h₃ h₄ (by omega) (by omega)
  have hne : rank (f + 4 * d) ≠ rank (f + 3 * d) := by
    intro heq
    have hh := h.inj h₄ h₃ heq
    omega
  exact ⟨hfirst, by omega⟩

theorem Admissible.four_term_prefix_target {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) {f d cut : ℕ} (hd : 0 < d)
    (h₀ : f ∈ S) (h₁ : f + d ∈ S) (h₂ : f + 2 * d ∈ S)
    (h₃ : f + 3 * d ∈ rankPrefix S rank cut)
    (hanchor : rank f < rank (f + d)) : f + 2 * d ∈ rankPrefix S rank cut :=
  ⟨h₂, (h.four_term_target_before hd h₀ h₁ h₂ h₃.1 hanchor).trans h₃.2⟩

theorem Admissible.five_term_prefix_target {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) {f d cut : ℕ} (hd : 0 < d)
    (h₀ : f ∈ S) (h₁ : f + d ∈ S) (h₂ : f + 2 * d ∈ S)
    (h₃ : f + 3 * d ∈ rankPrefix S rank cut) (h₄ : f + 4 * d ∈ S)
    (hanchor : rank f < rank (f + d)) : f + 4 * d ∈ rankPrefix S rank cut :=
  ⟨h₄, (h.five_term_targets_before hd h₀ h₁ h₂ h₃.1 h₄ hanchor).2.trans h₃.2⟩

noncomputable section
open Classical

private theorem missing_image_card_le {S : Set ℕ} [DecidablePred (· ∈ S)] (Y B : Finset ℕ) (f : ℕ → ℕ)
    (hinj : Set.InjOn f Y) (hmap : ∀ y ∈ Y, f y ∈ B) :
    (Y.filter (fun y => f y ∉ S)).card ≤ (B.filter (· ∉ S)).card := by
  have hinj' := hinj.mono (Finset.filter_subset (fun y => f y ∉ S) Y)
  have hsub : (Y.filter (fun y => f y ∉ S)).image f ⊆ B.filter (· ∉ S) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hyY, hyS⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hmap y hyY, hyS⟩
  exact (Finset.card_image_of_injOn hinj').symm.trans_le (Finset.card_le_card hsub)

/-- A failed forced target is charged either to that target or to its one required companion. -/
theorem target_card_le_with_companion {S T : Set ℕ} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)] (Y Z B : Finset ℕ)
    (target companion : ℕ → ℕ) (htinj : Set.InjOn target Y) (hcinj : Set.InjOn companion Y)
    (htmap : ∀ y ∈ Y, target y ∈ Z) (hcmap : ∀ y ∈ Y, companion y ∈ B)
    (hforce : ∀ y ∈ Y, companion y ∈ S → target y ∈ S → target y ∈ T) :
    Y.card ≤ (Z.filter (· ∈ T)).card + (Z.filter (· ∉ S)).card + (B.filter (· ∉ S)).card := by
  let Good := Y.filter (fun y => companion y ∈ S)
  have hgoodinj : Set.InjOn target Good := htinj.mono (Finset.filter_subset (fun y => companion y ∈ S) Y)
  have hgoodsub : Good.image target ⊆ Z.filter (· ∈ T) ∪ Z.filter (· ∉ S) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hyY, hyS⟩ := Finset.mem_filter.mp hy
    by_cases hzS : target y ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htmap y hyY, hforce y hyY hyS hzS⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htmap y hyY, hzS⟩)
  have hgood : Good.card ≤ (Z.filter (· ∈ T)).card + (Z.filter (· ∉ S)).card := by
    calc
      _ = (Good.image target).card := (Finset.card_image_of_injOn hgoodinj).symm
      _ ≤ (Z.filter (· ∈ T) ∪ Z.filter (· ∉ S)).card := Finset.card_le_card hgoodsub
      _ ≤ _ := Finset.card_union_le _ _
  have hbad := missing_image_card_le (S := S) Y B companion hcinj hcmap
  have hsplit := Finset.card_filter_add_card_filter_not (s := Y) (fun y => companion y ∈ S)
  change Good.card + _ = Y.card at hsplit
  omega

/-- The first alpha-cut map has one missing-companion charge. -/
theorem Admissible.four_term_source_card_le {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) {f cut : ℕ} (hf : f ∈ S) (Y Z B : Finset ℕ)
    (hpositive : ∀ d ∈ Y, 0 < d)
    (hsource : ∀ d ∈ Y, f + 3 * d ∈ rankPrefix S rank cut)
    (hbefore : ∀ d ∈ Y, f + d ∈ S → rank f < rank (f + d))
    (htarget : ∀ d ∈ Y, f + 2 * d ∈ Z) (hcompanion : ∀ d ∈ Y, f + d ∈ B) :
    Y.card ≤ (Z.filter (· ∈ rankPrefix S rank cut)).card +
      (Z.filter (· ∉ S)).card + (B.filter (· ∉ S)).card := by
  apply target_card_le_with_companion Y Z B (fun d => f + 2 * d) (fun d => f + d)
    (by intro a ha b hb he; dsimp only at he; omega)
    (by intro a ha b hb he; dsimp only at he; omega) htarget hcompanion
  intro d hd hdS htS
  exact h.four_term_prefix_target (hpositive d hd) hf hdS htS (hsource d hd) (hbefore d hd hdS)

/-- The second alpha-cut map has the two companion-hole charges from its five-term progression. -/
theorem Admissible.five_term_source_card_le {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) {f cut : ℕ} (hf : f ∈ S) (Y Z B₁ B₂ : Finset ℕ)
    (hpositive : ∀ d ∈ Y, 0 < d)
    (hsource : ∀ d ∈ Y, f + 3 * d ∈ rankPrefix S rank cut)
    (hbefore : ∀ d ∈ Y, f + d ∈ S → rank f < rank (f + d))
    (htarget : ∀ d ∈ Y, f + 4 * d ∈ Z)
    (hcompanion₁ : ∀ d ∈ Y, f + d ∈ B₁) (hcompanion₂ : ∀ d ∈ Y, f + 2 * d ∈ B₂) :
    Y.card ≤ (Z.filter (· ∈ rankPrefix S rank cut)).card + (Z.filter (· ∉ S)).card +
      (B₁.filter (· ∉ S)).card + (B₂.filter (· ∉ S)).card := by
  let Good := Y.filter (fun d => f + 2 * d ∈ S)
  have hgood : Good.card ≤ (Z.filter (· ∈ rankPrefix S rank cut)).card +
      (Z.filter (· ∉ S)).card + (B₁.filter (· ∉ S)).card := by
    apply target_card_le_with_companion Good Z B₁ (fun d => f + 4 * d) (fun d => f + d)
      (by intro a ha b hb he; dsimp only at he; omega)
      (by intro a ha b hb he; dsimp only at he; omega)
    · intro d hd
      exact htarget d (Finset.mem_filter.mp hd).1
    · intro d hd
      exact hcompanion₁ d (Finset.mem_filter.mp hd).1
    · intro d hd hdS htS
      obtain ⟨hdY, hdC⟩ := Finset.mem_filter.mp hd
      exact h.five_term_prefix_target (hpositive d hdY) hf hdS hdC (hsource d hdY) htS (hbefore d hdY hdS)
  have hbad := missing_image_card_le (S := S) Y B₂ (fun d => f + 2 * d)
    (by intro a ha b hb he; dsimp only at he; omega) hcompanion₂
  have hsplit := Finset.card_filter_add_card_filter_not (s := Y) (fun d => f + 2 * d ∈ S)
  change Good.card + _ = Y.card at hsplit
  omega

end

end Erdos197Density

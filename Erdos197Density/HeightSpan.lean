import Erdos197Density.HeightStages

namespace Erdos197Density

theorem heightIncreaseCount_monotone (color : PrincipalColor) : Monotone (heightIncreaseCount color) := by
  intro a b hab
  cases color <;> simp only [heightIncreaseCount] <;> omega

theorem heightIncreaseCount_short_span (color : PrincipalColor) {a c : ℕ}
    (hac : a ≤ c) (hca : c ≤ a + 2) :
    heightIncreaseCount color a ≤ heightIncreaseCount color c ∧
      heightIncreaseCount color c ≤ heightIncreaseCount color a + 1 := by
  cases color <;> simp only [heightIncreaseCount] <;> omega

theorem heightAtStage_eq_of_count_eq (color : PrincipalColor) {a b : ℕ}
    (h : heightIncreaseCount color a = heightIncreaseCount color b) :
    heightAtStage color a = heightAtStage color b := by
  unfold heightAtStage
  rw [h]

theorem heightAtStage_monotone (color : PrincipalColor) : Monotone (heightAtStage color) := by
  intro a b hab
  have hcount := heightIncreaseCount_monotone color hab
  unfold heightAtStage
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hcount)
  intro i hi hnot
  positivity

theorem heightStage_of_count_change {color : PrincipalColor} {s : ℕ}
    (hchange : heightIncreaseCount color s ≠ heightIncreaseCount color (s - 1)) :
    stageOperation s = some (.increaseHeight color) := by
  cases color <;> unfold heightIncreaseCount at hchange <;> unfold stageOperation <;>
    split_ifs <;> simp_all <;> omega

theorem heightStage_mod_sixty {color : PrincipalColor} {s : ℕ}
    (hs : stageOperation s = some (.increaseHeight color)) : s % 60 = 0 := by
  unfold stageOperation at hs
  split_ifs at hs <;> simp_all

theorem heightStage_unique_short_span {color : PrincipalColor} {a c s t : ℕ}
    (hspan : c ≤ a + 2) (has : a < s) (hsc : s ≤ c) (hat : a < t) (htc : t ≤ c)
    (hs : stageOperation s = some (.increaseHeight color))
    (ht : stageOperation t = some (.increaseHeight color)) : t = s := by
  have hsmod := heightStage_mod_sixty hs
  have htmod := heightStage_mod_sixty ht
  omega

/-- A span of at most three successive stages uses one height, or the two sides of one operation. -/
theorem heightAtStage_short_span (color : PrincipalColor) {a c : ℕ} (hac : a ≤ c) (hca : c ≤ a + 2) :
    heightAtStage color a = heightAtStage color c ∨
      ∃ s : ℕ, a < s ∧ s ≤ c ∧ stageOperation s = some (.increaseHeight color) ∧
        (∀ t : ℕ, a < t → t ≤ c → stageOperation t = some (.increaseHeight color) → t = s) ∧
        ∀ t : ℕ, a ≤ t → t ≤ c →
          heightAtStage color t = heightAtStage color (s - 1) ∨
            heightAtStage color t = heightAtStage color s := by
  by_cases heq : heightIncreaseCount color a = heightIncreaseCount color c
  · exact Or.inl (heightAtStage_eq_of_count_eq color heq)
  · have hspan := heightIncreaseCount_short_span color hac hca
    have hstep : heightIncreaseCount color c = heightIncreaseCount color a + 1 := by omega
    have hac' : a < c := by
      by_contra h
      have hceq : c = a := by omega
      exact heq (by rw [hceq])
    have hwitness : ∃ s : ℕ, a < s ∧ s ≤ c ∧
        heightIncreaseCount color (s - 1) = heightIncreaseCount color a ∧
        heightIncreaseCount color s = heightIncreaseCount color c := by
      by_cases hmiddle : heightIncreaseCount color (a + 1) = heightIncreaseCount color a
      · have hceq : c = a + 2 := by
          by_cases hfirst : c = a + 1
          · exact False.elim (heq (by rw [hfirst, hmiddle]))
          · omega
        refine ⟨c, hac', le_rfl, ?_, rfl⟩
        simpa only [hceq, show a + 2 - 1 = a + 1 by omega] using hmiddle
      · have hmono := heightIncreaseCount_monotone color (by omega : a + 1 ≤ c)
        have hmonoLower : heightIncreaseCount color a ≤ heightIncreaseCount color (a + 1) :=
          heightIncreaseCount_monotone color (by omega)
        refine ⟨a + 1, by omega, by omega, by simp, ?_⟩
        omega
    obtain ⟨s, has, hsc, hsold, hsnew⟩ := hwitness
    have hchange : heightIncreaseCount color s ≠ heightIncreaseCount color (s - 1) := by
      rw [hsold, hsnew]
      omega
    have hs := heightStage_of_count_change hchange
    refine Or.inr ⟨s, has, hsc, hs, ?_, ?_⟩
    · intro t hat htc ht
      exact heightStage_unique_short_span hca has hsc hat htc hs ht
    · intro t hat htc
      have htlo := heightIncreaseCount_monotone color hat
      have hthi := heightIncreaseCount_monotone color htc
      have htcases : heightIncreaseCount color t = heightIncreaseCount color a ∨
          heightIncreaseCount color t = heightIncreaseCount color c := by omega
      rcases htcases with ht | ht
      · exact Or.inl (heightAtStage_eq_of_count_eq color (ht.trans hsold.symm))
      · exact Or.inr (heightAtStage_eq_of_count_eq color (ht.trans hsnew.symm))

theorem heightAtStage_three_stage_span (color : PrincipalColor) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hca : c ≤ a + 2) :
    heightAtStage color a = heightAtStage color c ∨
      ∃ s : ℕ, a < s ∧ s ≤ c ∧ stageOperation s = some (.increaseHeight color) ∧
        (∀ t : ℕ, a < t → t ≤ c → stageOperation t = some (.increaseHeight color) → t = s) ∧
        ∀ t : ℕ, a ≤ t → t ≤ c →
          heightAtStage color t = heightAtStage color (s - 1) ∨
            heightAtStage color t = heightAtStage color s :=
  heightAtStage_short_span color (hab.trans hbc) hca

theorem heightAtStage_span (color : PrincipalColor) {a c : ℕ} (hac : a ≤ c) (hca : c ≤ a + 2) :
    (∀ t : ℕ, a ≤ t → t ≤ c → heightAtStage color t = heightAtStage color a) ∨
      ∃ s : ℕ, a < s ∧ s ≤ c ∧ stageOperation s = some (.increaseHeight color) ∧
        (∀ t : ℕ, a < t → t ≤ c → stageOperation t = some (.increaseHeight color) → t = s) ∧
        ∀ t : ℕ, a ≤ t → t ≤ c →
          heightAtStage color t = heightAtStage color (s - 1) ∨
            heightAtStage color t = heightAtStage color s := by
  rcases heightAtStage_short_span color hac hca with heq | hsplit
  · left
    intro t hat htc
    exact le_antisymm ((heightAtStage_monotone color htc).trans_eq heq.symm)
      (heightAtStage_monotone color hat)
  · exact Or.inr hsplit

end Erdos197Density

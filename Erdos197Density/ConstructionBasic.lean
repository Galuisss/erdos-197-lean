import Erdos197Density.Construction
import Erdos197Density.BinaryAddress
import Erdos197Density.KeyOrder

namespace Erdos197Density

namespace PhaseEvolution

theorem positivePartition (F : PhaseEvolution) (tailIndex : ℕ) :
    PositivePartition (F.red tailIndex) (F.blue tailIndex) (F.exceptional tailIndex) := by
  constructor
  · ext n
    change ((1 ≤ n ∧ _ ∧ _) ∨ (1 ≤ n ∧ _ ∧ _)) ∨ (1 ≤ n ∧ _) ↔ 1 ≤ n
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hn
      by_cases ht : liftedPoint tailIndex n ∈ F.transferred
      · exact Or.inr ⟨hn, ht⟩
      · cases hc : F.nominalColor (liftedPoint tailIndex n) with
        | red => exact Or.inl (Or.inl ⟨hn, rfl, ht⟩)
        | blue => exact Or.inl (Or.inr ⟨hn, rfl, ht⟩)
  · apply Set.disjoint_left.mpr
    intro n hnR hnB
    have h := hnR.2.1.symm.trans hnB.2.1
    cases h
  · exact Set.disjoint_left.mpr fun _ hnR hnE => hnR.2.2 hnE.2
  · exact Set.disjoint_left.mpr fun _ hnB hnE => hnB.2.2 hnE.2

theorem principalKey_injective (color : PrincipalColor) :
    Function.Injective (principalKey color) := by
  intro x y hxy
  have haddress := congrArg (fun p : ℤ ×ₗ ℝ => (ofLex p).2) hxy
  change (binaryAddress x : ℝ) = (binaryAddress y : ℝ) at haddress
  exact binaryAddress_injective (Rat.cast_injective haddress)

end PhaseEvolution

/-- A moving integer height followed by the binary address. -/
noncomputable def movingHeightKey (height : ℕ → ℝ) (n : ℕ) : ℤ ×ₗ ℝ :=
  toLex (⌊height n + (binaryAddress n : ℝ)⌋, (binaryAddress n : ℝ))

theorem movingHeightKey_injective (height : ℕ → ℝ) :
    Function.Injective (movingHeightKey height) := by
  intro x y hxy
  have haddress := congrArg (fun p : ℤ ×ₗ ℝ => (ofLex p).2) hxy
  change (binaryAddress x : ℝ) = (binaryAddress y : ℝ) at haddress
  exact binaryAddress_injective (Rat.cast_injective haddress)

theorem movingHeightKey_lt_same_height (height : ℕ → ℝ) {x y : ℕ}
    (hheight : height x = height y) :
    movingHeightKey height x < movingHeightKey height y ↔
      binaryAddress x < binaryAddress y := by
  have hcast : (binaryAddress x : ℝ) < (binaryAddress y : ℝ) ↔
      binaryAddress x < binaryAddress y := by exact_mod_cast Iff.rfl
  rw [← hcast]
  simp only [movingHeightKey, Prod.Lex.lt_iff, hheight]
  constructor
  · rintro (hfloor | ⟨_, haddress⟩)
    · by_contra h
      change ⌊height y + (binaryAddress x : ℝ)⌋ <
        ⌊height y + (binaryAddress y : ℝ)⌋ at hfloor
      have hmono := Int.floor_mono (show height y + (binaryAddress y : ℝ) ≤
          height y + (binaryAddress x : ℝ) by linarith)
      omega
    · exact haddress
  · intro haddress
    have hmono := Int.floor_mono (show height y + (binaryAddress x : ℝ) ≤
        height y + (binaryAddress y : ℝ) by linarith)
    rcases lt_or_eq_of_le hmono with hfloor | hfloor
    · exact Or.inl hfloor
    · exact Or.inr ⟨hfloor, haddress⟩

/-- One point whose integer part stays fixed permits comparison at a common height. -/
theorem movingHeightKey_lt_of_floor_stable (height : ℕ → ℝ) {x y : ℕ}
    (hstable :
      ⌊height x + (binaryAddress x : ℝ)⌋ = ⌊height y + (binaryAddress x : ℝ)⌋ ∨
      ⌊height x + (binaryAddress y : ℝ)⌋ = ⌊height y + (binaryAddress y : ℝ)⌋) :
    movingHeightKey height x < movingHeightKey height y ↔
      binaryAddress x < binaryAddress y := by
  rcases hstable with hx | hy
  · have hkey : movingHeightKey height x = movingHeightKey (fun _ => height y) x := by
      simp only [movingHeightKey, hx]
    rw [hkey]
    exact movingHeightKey_lt_same_height (fun _ => height y) rfl
  · have hkey : movingHeightKey height y = movingHeightKey (fun _ => height x) y := by
      simp only [movingHeightKey, hy]
    rw [hkey]
    exact movingHeightKey_lt_same_height (fun _ => height x) rfl

/-- Diverging heights give every key only finitely many predecessors. -/
theorem movingHeightKey_finite_predecessors (S : Set ℕ) (height : ℕ → ℝ)
    (hheight : Filter.Tendsto height Filter.atTop Filter.atTop) (x : ℕ) :
    (keyPredecessors S (movingHeightKey height) x).Finite := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hheight.eventually_ge_atTop (⌊height x + (binaryAddress x : ℝ)⌋ + 1 : ℝ))
  apply (Set.finite_Iio N).subset
  intro n hn
  have hkey := Prod.Lex.lt_iff.mp hn.2
  have hfloor : ⌊height n + (binaryAddress n : ℝ)⌋ ≤
      ⌊height x + (binaryAddress x : ℝ)⌋ :=
    hkey.elim (fun h => h.le) (fun h => h.1.le)
  change n < N
  by_contra h
  have hbound := hN n (by omega)
  have haddress : (0 : ℝ) ≤ binaryAddress n := by
    exact_mod_cast binaryAddress_nonneg n
  have hfloorR : (⌊height n + (binaryAddress n : ℝ)⌋ : ℝ) ≤
      ⌊height x + (binaryAddress x : ℝ)⌋ := by exact_mod_cast hfloor
  have hupper := Int.lt_floor_add_one (height n + (binaryAddress n : ℝ))
  linarith

namespace PhaseEvolution

theorem principalKey_lt_same_stage (color : PrincipalColor) {x y : ℕ}
    (hstage : layerStage (layer x) = layerStage (layer y)) :
    principalKey color x < principalKey color y ↔ binaryAddress x < binaryAddress y := by
  exact movingHeightKey_lt_same_height
    (fun n => heightAtStage color (layerStage (layer n))) (congrArg (heightAtStage color) hstage)

theorem principalKey_mid_same_stage (color : PrincipalColor) {x y z : ℕ}
    (hxy : x < y) (hap : x + z = 2 * y)
    (hstage_xy : layerStage (layer x) = layerStage (layer y))
    (hstage_yz : layerStage (layer y) = layerStage (layer z)) :
    (principalKey color y < principalKey color x ↔ principalKey color y < principalKey color z) := by
  rw [principalKey_lt_same_stage color hstage_xy.symm,
    principalKey_lt_same_stage color hstage_yz]
  exact binaryAddress_mid hxy hap

end PhaseEvolution

end Erdos197Density

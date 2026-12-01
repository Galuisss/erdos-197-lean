import Erdos197Density.NoSplitDefinition
import Erdos197Density.PrincipalOrder

namespace Erdos197Density
namespace PhaseGrid

open Filter
open PhaseEvolution

theorem noSplit_one_mem (k : ℕ) : (1 : ℚ) ∈ noSplitEvolution.phases k := by
  simp [noSplitEvolution]

theorem noSplit_phase_bounds (k : ℕ) (a : ℚ) (ha : a ∈ noSplitEvolution.phases k) :
    (1 : ℚ) ≤ a ∧ a < 2 := by
  simp only [noSplitEvolution, Finset.mem_singleton] at ha
  subst a
  norm_num

theorem noSplit_nominalAt (k : ℕ) (u : ℚ) : noSplitEvolution.nominalAt k u =
    if k % 2 = 0 then .red else .blue := by
  unfold nominalAt leafIndex
  have hcard : (({1} : Finset ℚ).filter (· ≤ u)).card ≤ 1 :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hzero : (({1} : Finset ℚ).filter (· ≤ u)).card - 1 = 0 := by omega
  simp only [noSplitEvolution, hzero, Nat.add_zero]

theorem noSplit_nominalColor (n : ℕ) : noSplitEvolution.nominalColor n =
    if layer n % 2 = 0 then .red else .blue := noSplit_nominalAt _ _

theorem noSplit_color_eq_iff (m n : ℕ) :
    noSplitEvolution.nominalColor m = noSplitEvolution.nominalColor n ↔
      layer m % 2 = layer n % 2 := by
  rw [noSplit_nominalColor, noSplit_nominalColor]
  split_ifs <;> simp_all

theorem noSplit_selected_or_double (k : ℕ) (a : ℚ) (ha : a ∈ noSplitEvolution.phases k) :
    noSplitEvolution.selectedBoundary k a ∨ noSplitEvolution.selectedBoundary (k + 1) a := by
  apply selected_or_double_of_nominal noSplitEvolution
    (fun _ _ _ => by simp [noSplitEvolution]) (fun k a _ => ?_) k ha
  rw [noSplit_nominalAt, noSplit_nominalAt]
  split_ifs <;> simp_all <;> omega

theorem noSplit_principal_three_stages :
    ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ x y z : ℕ, ∀ color : PrincipalColor,
      0 < x → x < y → x + z = 2 * y → layerStage (layer y) = l →
      noSplitEvolution.nominalColor y = color → noSplitEvolution.nominalColor z = color →
      y ∉ noSplitEvolution.transferred → z ∉ noSplitEvolution.transferred →
      (l - 1 ≤ layerStage (layer x) ∧ layerStage (layer x) ≤ l) ∧
        l ≤ layerStage (layer z) ∧ layerStage (layer z) ≤ l + 1 := by
  have hdouble : ∀ v : ℝ, 1 ≤ v →
      noSplitEvolution.nominalColorReal (2 * v) = noSplitEvolution.nominalColorReal v →
      ∃ a b : ℚ, noSplitEvolution.middleChild (realLayer v) = some (a, b) ∧
        (a : ℝ) ≤ v / (2 : ℝ) ^ realLayer v ∧ v / (2 : ℝ) ^ realLayer v < b := by
    intro v hv heq
    exact (noSplitEvolution.nominalColorReal_double_ne_of_phases_eq hv rfl heq).elim
  have hmargin : ∀ᶠ k : ℕ in atTop, ∀ a b : ℚ,
      noSplitEvolution.middleChild k = some (a, b) →
        100 * boundaryWidth ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k * (2 - (b : ℝ)) := by
    exact Eventually.of_forall (by simp [noSplitEvolution])
  obtain ⟨l₀, hl₀⟩ := principal_old_endpoint_excluded_of_geometry noSplitEvolution
    noSplit_one_mem hdouble hmargin noSplit_selected_or_double
  refine ⟨l₀, ?_⟩
  intro l hl x y z color hx hxy hap hstage hyColor hzColor hyRetained hzRetained
  exact three_stage_indices hx hxy hap hstage
    (hl₀ l hl x y z color hx hxy hap hstage hyColor hzColor hyRetained hzRetained)

theorem noSplit_rightEndpoint_eq_two {n : ℕ} (hn : 0 < n) {b : ℚ}
    (hb : noSplitEvolution.rightEndpoint (layer n) (phase n) b) : b = 2 := by
  have hphase : (1 : ℚ) ≤ phase n := by
    apply (le_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ layer n)).mpr
    simpa only [one_mul] using
      (show (2 : ℚ) ^ layer n ≤ n by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  have hmem : b = 2 ∨ b = 1 := by simpa [noSplitEvolution] using hb.1
  rcases hmem with h | rfl
  · exact h
  · linarith [hb.2.1]

private theorem noSplit_same_upper_layer {x y z : ℕ} (hx : 0 < x) (hxy : x < y)
    (hap : x + z = 2 * y)
    (hcolor : noSplitEvolution.nominalColor y = noSplitEvolution.nominalColor z) :
    layer y = layer z := by
  have hyz : y < z := by omega
  have hlow : layer y ≤ layer z := Nat.log_mono_right hyz.le
  have hyupper : y < 2 ^ (layer y + 1) := Nat.lt_pow_succ_log_self (by decide) y
  have hzlower : 2 ^ layer z ≤ z := Nat.pow_log_le_self 2 (by omega)
  have hhigh : layer z < layer y + 2 := by
    by_contra h
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show layer y + 2 ≤ layer z by omega)
    have heq : 2 ^ (layer y + 2) = 2 * 2 ^ (layer y + 1) := by rw [show layer y + 2 = layer y + 1 + 1 by omega, pow_succ]; omega
    omega
  have hparity := (noSplit_color_eq_iff y z).mp hcolor
  omega

/-- The one-leaf instance of the shared right-neighborhood geometry. -/
theorem noSplit_right_neighborhood_same_stage : ∃ X₀ : ℕ, ∀ x y z : ℕ,
    X₀ ≤ x → 0 < x → x < y → x + z = 2 * y → ∀ color : PrincipalColor,
      noSplitEvolution.nominalColor y = color → noSplitEvolution.nominalColor z = color →
      ∀ a b c : ℚ,
      noSplitEvolution.rightEndpoint (layer x) (phase x) a →
      noSplitEvolution.rightEndpoint (layer y) (phase y) b →
      noSplitEvolution.rightEndpoint (layer z) (phase z) c →
      let U := (2 : ℝ) ^ layer x * (a : ℝ)
      let V := (2 : ℝ) ^ layer y * (b : ℝ)
      let W := (2 : ℝ) ^ layer z * (c : ℝ)
      U - 10 * boundaryWidth U ≤ x → V - 10 * boundaryWidth V ≤ y → W - 10 * boundaryWidth W ≤ z →
      layerStage (layer x) = layerStage (layer y) ∧ layerStage (layer y) = layerStage (layer z) := by
  refine ⟨0, ?_⟩
  intro x y z _ hx hxy hap color hyColor hzColor a b c _ hyb _
  dsimp only
  intro _ hstrip _
  have hb : b = 2 := noSplit_rightEndpoint_eq_two (by omega) hyb
  subst b
  have hyzLayer : layer y = layer z := noSplit_same_upper_layer hx hxy hap (hyColor.trans hzColor.symm)
  have hpowpos : (0 : ℝ) < 2 ^ layer y := by positivity
  have hden : (40 : ℝ) ≤ (1 + (layer y + 1 : ℕ)) ^ 100 := by
    calc
      (40 : ℝ) ≤ 2 ^ (100 : ℕ) := by norm_num
      _ ≤ _ := by gcongr; norm_cast; omega
  have hwidth : 20 * boundaryWidth ((2 : ℝ) ^ layer y * 2) ≤ (2 : ℝ) ^ layer y := by
    rw [← pow_succ, boundaryWidth_dyadic]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hden hpowpos.le]
  have hzupper : (z : ℝ) < (2 : ℝ) ^ layer y * 2 := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) z
    change z < 2 ^ (layer z + 1) at h
    rw [← hyzLayer, pow_succ] at h
    exact_mod_cast h
  norm_num only [Rat.cast_ofNat] at hstrip
  have hapR : (x : ℝ) + z = 2 * y := by exact_mod_cast hap
  have hxlower : 2 ^ layer y ≤ x := by
    have : (2 : ℝ) ^ layer y ≤ x := by linarith
    exact_mod_cast this
  have hlower : layer y ≤ layer x := (Nat.le_log_iff_pow_le (by decide) (by omega : x ≠ 0)).mpr hxlower
  have hupper : layer x ≤ layer y := Nat.log_mono_right hxy.le
  have hxyLayer : layer x = layer y := le_antisymm hupper hlower
  exact ⟨congrArg layerStage hxyLayer, congrArg layerStage hyzLayer⟩

theorem noSplit_eventually_principal_permutable : ∃ tail₀ : ℕ,
    ∀ tailIndex : ℕ, tail₀ ≤ tailIndex →
      Permutable (noSplitEvolution.red tailIndex) ∧ Permutable (noSplitEvolution.blue tailIndex) := by
  exact principal_permutable_of_key_mid noSplitEvolution
    (principalKey_mid_of_geometry noSplitEvolution noSplit_one_mem noSplit_phase_bounds
      noSplit_principal_three_stages noSplit_right_neighborhood_same_stage)

end PhaseGrid
end Erdos197Density

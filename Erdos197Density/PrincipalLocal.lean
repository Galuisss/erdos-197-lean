import Erdos197Density.NominalSplits
import Erdos197Density.TransitionUpper
import Erdos197Density.HeightNeighborhood

namespace Erdos197Density

/-- The local old-endpoint exclusion uses only the stated ordering geometry. -/
theorem principal_old_endpoint_excluded_of_geometry (F : PhaseEvolution)
    (hone : ∀ k, (1 : ℚ) ∈ F.phases k)
    (hdouble : ∀ v : ℝ, 1 ≤ v → F.nominalColorReal (2 * v) = F.nominalColorReal v →
      ∃ a b : ℚ, F.middleChild (PhaseEvolution.realLayer v) = some (a, b) ∧
        (a : ℝ) ≤ v / (2 : ℝ) ^ PhaseEvolution.realLayer v ∧
          v / (2 : ℝ) ^ PhaseEvolution.realLayer v < b)
    (hmargin : ∀ᶠ k : ℕ in Filter.atTop, ∀ a b : ℚ, F.middleChild k = some (a, b) →
      100 * boundaryWidth ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k * (2 - (b : ℝ)))
    (hselected : ∀ k : ℕ, ∀ a ∈ F.phases k, F.selectedBoundary k a ∨ F.selectedBoundary (k + 1) a) :
    ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ x y z : ℕ, ∀ color : PrincipalColor,
      0 < x → x < y → x + z = 2 * y → layerStage (PhaseEvolution.layer y) = l →
      F.nominalColor y = color → F.nominalColor z = color →
      y ∉ F.transferred → z ∉ F.transferred → stageBoundary (l - 1) < x := by
  classical
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hmargin
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (stageBoundary_absorbed_by_quarter_width 1 (by norm_num))
  refine ⟨max 4 (max (K + 2) (L + 1)), ?_⟩
  intro l hl x y z color hx hxy hap hstage hyColor hzColor hyRetained hzRetained
  have hl4 : 4 ≤ l := (le_max_left _ _).trans hl
  have hlK : K + 2 ≤ l := (le_max_left _ _).trans ((le_max_right _ _).trans hl)
  have hlL : L + 1 ≤ l := (le_max_right _ _).trans ((le_max_right _ _).trans hl)
  by_contra h
  have hxold : x ≤ stageBoundary (l - 1) := by omega
  have hypos : y ≠ 0 := by omega
  have hyLower : stageBoundary l ≤ y := PhaseEvolution.point_stage_lower hypos
    (by simpa only [hstage] using (le_refl l))
  have hMl4 : (4 : ℝ) ≤ stageBoundary l := by
    have hself : l ≤ stageBoundary l := stageBoundary_strictMono.le_apply
    exact_mod_cast (show 4 ≤ stageBoundary l by omega)
  have hgap : 16 * stageBoundary (l - 1) ≤ stageBoundary l := by
    simpa only [show l - 1 + 1 = l by omega] using stageBoundary_gap (l - 1)
  have hyLowerR : (stageBoundary l : ℝ) ≤ y := by exact_mod_cast hyLower
  have hxOldR : (x : ℝ) ≤ stageBoundary (l - 1) := by exact_mod_cast hxold
  have hgapR : (16 : ℝ) * stageBoundary (l - 1) ≤ stageBoundary l := by exact_mod_cast hgap
  have hxposR : (0 : ℝ) < x := by exact_mod_cast hx
  have hapR : (x : ℝ) + z = 2 * y := by exact_mod_cast hap
  let v : ℝ := (z : ℝ) / 2
  let k := PhaseEvolution.realLayer v
  let P : ℝ := 2 ^ k
  have hvLower : (stageBoundary l : ℝ) / 2 ≤ v := by dsimp [v]; linarith
  have hvone : 1 ≤ v := by linarith
  have hvy : v < (y : ℝ) := by dsimp [v]; linarith
  have hvz : 2 * v = (z : ℝ) := by dsimp [v]; ring
  have hPpos : 0 < P := by dsimp [P]; positivity
  have hvBounds := PhaseEvolution.realLayer_bounds hvone
  change P ≤ v ∧ v < (2 : ℝ) ^ (k + 1) at hvBounds
  rw [pow_succ] at hvBounds
  have hMlP : (stageBoundary l : ℝ) < 4 * P := by dsimp [P] at hPpos; dsimp [P]; linarith
  have hlk : l ≤ k + 2 := by
    have hEl : l ≤ stageExponent l := stageExponent_strictMono.le_apply
    have hMpow : (2 : ℝ) ^ l ≤ stageBoundary l := by
      have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hEl
      simpa only [stageBoundary, Nat.cast_pow, Nat.cast_ofNat] using hp
    by_contra hkl
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show k + 3 ≤ l by omega)
    rw [pow_add] at hp
    norm_num at hp
    dsimp [P] at hMlP
    linarith
  have hkK : K ≤ k := by omega
  have hOld : ∀ u : ℝ, (stageBoundary l : ℝ) / 4 ≤ u → (x : ℝ) < boundaryWidth u := by
    intro u hu
    have hidx : L ≤ l - 1 := by omega
    have hbound := hL (l - 1) hidx u (by simpa only [show l - 1 + 1 = l by omega] using hu)
    have hbound' : (stageBoundary (l - 1) : ℝ) < boundaryWidth u := by simpa only [one_mul] using hbound
    exact hxOldR.trans_lt hbound'
  have hxWidthP : (x : ℝ) < boundaryWidth P := hOld P (by linarith)
  have hwP : 0 < boundaryWidth P := by
    apply boundaryWidth_pos
    exact one_le_pow₀ (by norm_num)
  have hyRealColor : F.nominalColorReal (y : ℝ) = color :=
    (F.nominalColorReal_natCast y).trans hyColor
  have hzRealColor : F.nominalColorReal (z : ℝ) = color :=
    (F.nominalColorReal_natCast z).trans hzColor
  have hdoubleColor : F.nominalColorReal (2 * v) = color := by simpa only [hvz] using hzRealColor
  by_cases hsame : F.nominalColorReal (2 * v) = F.nominalColorReal v
  · obtain ⟨a, b, hchild, hlo, hhi⟩ := hdouble v hvone hsame
    have hleft : P * (a : ℝ) ≤ v := by simpa only [mul_comm] using (le_div_iff₀ hPpos).mp hlo
    have hright : v < P * (b : ℝ) := by simpa only [mul_comm] using (div_lt_iff₀ hPpos).mp hhi
    have hsep := hK k hkK a b hchild
    change 100 * boundaryWidth P ≤ P * (2 - (b : ℝ)) at hsep
    have hyP : P ≤ (y : ℝ) := hvBounds.1.trans hvy.le
    have hyUpper : (y : ℝ) < 2 * P := by dsimp [v] at hright; nlinarith
    have hyNatLower : 2 ^ k ≤ y := by dsimp [P] at hyP; exact_mod_cast hyP
    have hyNatUpper : y < 2 ^ (k + 1) := by
      have hpow : (2 : ℝ) ^ (k + 1) = 2 * P := by simp [P, pow_succ, mul_comm]
      rw [← hpow] at hyUpper
      exact_mod_cast hyUpper
    have hyT : y ∈ F.transitionPoints := by
      refine ⟨k, a, b, hchild, hyNatLower, hyNatUpper, ?_, ?_⟩
      · change P * (a : ℝ) - boundaryWidth P ≤ y
        linarith
      · change (y : ℝ) ≤ P * (b : ℝ) + boundaryWidth P
        dsimp [v] at hright
        linarith
    exact hyRetained (Or.inl (Or.inr hyT))
  · have hdiff : F.nominalColorReal v ≠ F.nominalColorReal (y : ℝ) := by
      rw [hyRealColor]
      have hne : color ≠ F.nominalColorReal v := by simpa only [hdoubleColor] using hsame
      exact Ne.symm hne
    have hex : ∃ Q : ℝ, F.physicalBoundary Q ∧ v < Q ∧ Q ≤ y := by
      by_contra hno
      apply hdiff
      apply F.nominalColorReal_eq_of_no_boundary hone hvone hvy.le
      intro Q hvQ hQy hQ
      exact hno ⟨Q, hQ, hvQ, hQy⟩
    obtain ⟨Q, ⟨j, a, ha, hQ⟩, hvQ, hQy⟩ := hex
    have hQbase : (stageBoundary l : ℝ) / 4 ≤ Q := by linarith
    have hQpos : 0 < Q := by linarith
    rcases hselected j a ha with hsel | hsel
    · have hxWidthQ := hOld Q hQbase
      have hdist : |(y : ℝ) - Q| ≤ boundaryWidth Q := by
        rw [abs_of_nonneg (sub_nonneg.mpr hQy)]
        dsimp [v] at hvQ
        linarith
      have hyG : y ∈ F.boundaryPoints := ⟨j, a, hsel, by simpa only [hQ] using hdist⟩
      exact hyRetained (Or.inl (Or.inl hyG))
    · have hDbase : (stageBoundary l : ℝ) / 4 ≤ 2 * Q := by linarith
      have hxWidthD := hOld (2 * Q) hDbase
      have hdist : |(z : ℝ) - 2 * Q| ≤ boundaryWidth (2 * Q) := by
        apply abs_le.mpr
        dsimp [v] at hvQ
        constructor <;> linarith
      have hD : 2 * Q = (2 : ℝ) ^ (j + 1) * (a : ℝ) := by rw [hQ, pow_succ]; ring
      have hzG : z ∈ F.boundaryPoints := ⟨j + 1, a, hsel, by simpa only [hD] using hdist⟩
      exact hzRetained (Or.inl (Or.inl hzG))

theorem stageBoundary_le_iff_le_pointStage {n : ℕ} (hn : n ≠ 0) (s : ℕ) :
    stageBoundary s ≤ n ↔ s ≤ layerStage (PhaseEvolution.layer n) := by
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn).symm.trans
    (stageExponent_le_iff_le_layerStage s (PhaseEvolution.layer n))

theorem pointStage_monotone : Monotone (fun n : ℕ => layerStage (PhaseEvolution.layer n)) := by
  intro x y hxy
  exact layerStage_monotone (Nat.log_mono_right hxy)

theorem three_stage_indices {l x y z : ℕ} (hx : 0 < x) (hxy : x < y)
    (hap : x + z = 2 * y) (hstage : layerStage (PhaseEvolution.layer y) = l)
    (hold : stageBoundary (l - 1) < x) :
    (l - 1 ≤ layerStage (PhaseEvolution.layer x) ∧ layerStage (PhaseEvolution.layer x) ≤ l) ∧
      l ≤ layerStage (PhaseEvolution.layer z) ∧ layerStage (PhaseEvolution.layer z) ≤ l + 1 := by
  have hyz : y < z := by omega
  have hxstage := (stageBoundary_le_iff_le_pointStage (by omega : x ≠ 0) (l - 1)).mp hold.le
  have hxupper : layerStage (PhaseEvolution.layer x) ≤ l := by simpa only [hstage] using pointStage_monotone hxy.le
  have hzlower : l ≤ layerStage (PhaseEvolution.layer z) := by simpa only [hstage] using pointStage_monotone hyz.le
  have hybound : y < stageBoundary (l + 1) := PhaseEvolution.point_lt_stageBoundary
    (by simpa only [hstage] using (le_refl l))
  have hgap := stageBoundary_gap (l + 1)
  rw [show l + 1 + 1 = l + 2 by omega] at hgap
  have hzbound : z < stageBoundary (l + 2) := by omega
  refine ⟨⟨hxstage, hxupper⟩, hzlower, ?_⟩
  by_contra h
  have hzstage : l + 2 ≤ layerStage (PhaseEvolution.layer z) := by omega
  have hbound := (stageBoundary_le_iff_le_pointStage (by omega : z ≠ 0) (l + 2)).mpr hzstage
  omega

namespace PhaseGrid

theorem principal_old_endpoint_excluded :
    ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ x y z : ℕ, ∀ color : PrincipalColor,
      0 < x → x < y → x + z = 2 * y → layerStage (PhaseEvolution.layer y) = l →
      evolution.nominalColor y = color → evolution.nominalColor z = color →
      y ∉ evolution.transferred → z ∉ evolution.transferred → stageBoundary (l - 1) < x := by
  apply principal_old_endpoint_excluded_of_geometry evolution evolution_one_mem
  · intro v hv hsame
    exact (evolution_double_same_in_middle hv hsame).2
  · filter_upwards [eventually_width_small_for_split] with k hsmall
    intro a b hchild
    by_cases hsplit : splitAtLayer k
    · have hpair : splitCuts (completedSplits k) = (a, b) :=
        Option.some.inj (by simpa only [evolution, ite_eq_left hsplit] using hchild)
      have hmargin := (split_endpoint_width_margin k k (by omega) hsmall).2
      simpa only [hpair] using hmargin
    · simp [evolution, hsplit] at hchild
  · exact evolution_selected_or_double

theorem principal_three_stages :
    ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ x y z : ℕ, ∀ color : PrincipalColor,
      0 < x → x < y → x + z = 2 * y → layerStage (PhaseEvolution.layer y) = l →
      evolution.nominalColor y = color → evolution.nominalColor z = color →
      y ∉ evolution.transferred → z ∉ evolution.transferred →
      (l - 1 ≤ layerStage (PhaseEvolution.layer x) ∧ layerStage (PhaseEvolution.layer x) ≤ l) ∧
        l ≤ layerStage (PhaseEvolution.layer z) ∧ layerStage (PhaseEvolution.layer z) ≤ l + 1 := by
  obtain ⟨l₀, hl₀⟩ := principal_old_endpoint_excluded
  refine ⟨l₀, ?_⟩
  intro l hl x y z color hx hxy hap hstage hyColor hzColor hyRetained hzRetained
  exact three_stage_indices hx hxy hap hstage
    (hl₀ l hl x y z color hx hxy hap hstage hyColor hzColor hyRetained hzRetained)

end PhaseGrid
end Erdos197Density

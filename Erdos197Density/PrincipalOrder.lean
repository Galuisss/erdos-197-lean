import Erdos197Density.PrincipalRight
import Erdos197Density.HeightSpan
import Erdos197Density.Rank

namespace Erdos197Density

private theorem floor_eq_between_heights {a b old new address : ℝ}
    (ha : a = old ∨ a = new) (hb : b = old ∨ b = new)
    (hfloor : ⌊old + address⌋ = ⌊new + address⌋) : ⌊a + address⌋ = ⌊b + address⌋ := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

namespace PhaseEvolution

theorem changingAddress_reflection {s x y z : ℕ} {color : PrincipalColor}
    (hs : stageOperation s = some (.increaseHeight color)) (hap : x + z = 2 * y)
    (hy : changingAddress color s y)
    (hend : changingAddress color s x ∨ changingAddress color s z) :
    changingAddress color s x ∧ changingAddress color s y ∧ changingAddress color s z := by
  obtain ⟨r, _, hr⟩ := changingAddress_single_residue hs
  let q := heightModulus (heightIncreaseCount color s)
  have hyres : y % q = r := (hr y).mp hy
  have hAPmod : Nat.ModEq q (x + z) (y + y) := by
    have heq : x + z = y + y := by omega
    rw [heq]
  rcases hend with hx | hz
  · have hxres : x % q = r := (hr x).mp hx
    have hxy : Nat.ModEq q x y := hxres.trans hyres.symm
    have hzy := hxy.add_left_cancel hAPmod
    change z % q = y % q at hzy
    have hzres : z % q = r := hzy.trans hyres
    exact ⟨hx, hy, (hr z).mpr hzres⟩
  · have hzres : z % q = r := (hr z).mp hz
    have hzy : Nat.ModEq q z y := hzres.trans hyres.symm
    have hxy := hzy.add_right_cancel hAPmod
    change x % q = y % q at hxy
    have hxres : x % q = r := hxy.trans hyres
    exact ⟨(hr x).mpr hxres, hy, hz⟩

end PhaseEvolution

namespace PhaseGrid

/-- Shared principal-key ordering from local and right-endpoint geometry. -/
theorem principalKey_mid_of_geometry (F : PhaseEvolution)
    (hone : ∀ k, (1 : ℚ) ∈ F.phases k)
    (hbounds : ∀ k a, a ∈ F.phases k → (1 : ℚ) ≤ a ∧ a < 2)
    (hLocalGeometry : ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ x y z : ℕ, ∀ color : PrincipalColor,
      0 < x → x < y → x + z = 2 * y → layerStage (PhaseEvolution.layer y) = l →
      F.nominalColor y = color → F.nominalColor z = color → y ∉ F.transferred → z ∉ F.transferred →
      (l - 1 ≤ layerStage (PhaseEvolution.layer x) ∧ layerStage (PhaseEvolution.layer x) ≤ l) ∧
        l ≤ layerStage (PhaseEvolution.layer z) ∧ layerStage (PhaseEvolution.layer z) ≤ l + 1)
    (hRightGeometry : ∃ X₀ : ℕ, ∀ x y z : ℕ, X₀ ≤ x → 0 < x → x < y → x + z = 2 * y →
      ∀ color : PrincipalColor, F.nominalColor y = color → F.nominalColor z = color → ∀ a b c : ℚ,
      F.rightEndpoint (PhaseEvolution.layer x) (PhaseEvolution.phase x) a →
      F.rightEndpoint (PhaseEvolution.layer y) (PhaseEvolution.phase y) b →
      F.rightEndpoint (PhaseEvolution.layer z) (PhaseEvolution.phase z) c →
      let U := (2 : ℝ) ^ PhaseEvolution.layer x * (a : ℝ)
      let V := (2 : ℝ) ^ PhaseEvolution.layer y * (b : ℝ)
      let W := (2 : ℝ) ^ PhaseEvolution.layer z * (c : ℝ)
      U - 10 * boundaryWidth U ≤ x → V - 10 * boundaryWidth V ≤ y → W - 10 * boundaryWidth W ≤ z →
      layerStage (PhaseEvolution.layer x) = layerStage (PhaseEvolution.layer y) ∧
        layerStage (PhaseEvolution.layer y) = layerStage (PhaseEvolution.layer z)) :
    ∃ X₀ : ℕ, ∀ x y z : ℕ, X₀ ≤ x →
    x < y → x + z = 2 * y → ∀ color : PrincipalColor,
      F.nominalColor x = color → F.nominalColor y = color → F.nominalColor z = color →
      x ∉ F.transferred → y ∉ F.transferred → z ∉ F.transferred →
      (PhaseEvolution.principalKey color y < PhaseEvolution.principalKey color x ↔
        PhaseEvolution.principalKey color y < PhaseEvolution.principalKey color z) := by
  classical
  obtain ⟨L₀, hLocal⟩ := hLocalGeometry
  obtain ⟨XR, hRight⟩ := hRightGeometry
  refine ⟨max XR (stageBoundary (max L₀ 4)), ?_⟩
  intro x y z hxCut hxy hap color hxColor hyColor hzColor hxRetained hyRetained hzRetained
  have hxXR : XR ≤ x := (le_max_left _ _).trans hxCut
  have hxStage : stageBoundary (max L₀ 4) ≤ x := (le_max_right _ _).trans hxCut
  have hbasePos : 1 ≤ stageBoundary (max L₀ 4) := Nat.one_le_two_pow
  have hx : 0 < x := by omega
  have hy : 0 < y := by omega
  have hyz : y < z := by omega
  have hz : 0 < z := by omega
  let a := layerStage (PhaseEvolution.layer x)
  let b := layerStage (PhaseEvolution.layer y)
  let c := layerStage (PhaseEvolution.layer z)
  let height := fun n => heightAtStage color (layerStage (PhaseEvolution.layer n))
  have hbLarge : max L₀ 4 ≤ b := (stageBoundary_le_iff_le_pointStage (by omega : y ≠ 0) _).mp
    (hxStage.trans hxy.le)
  have hthree := hLocal b ((le_max_left _ _).trans hbLarge) x y z color hx hxy hap rfl
    hyColor hzColor hyRetained hzRetained
  change (b - 1 ≤ a ∧ a ≤ b) ∧ b ≤ c ∧ c ≤ b + 1 at hthree
  have hb4 : 4 ≤ b := (le_max_right _ _).trans hbLarge
  have hac : a ≤ c := hthree.1.2.trans hthree.2.1
  have hca : c ≤ a + 2 := by omega
  rcases heightAtStage_span color hac hca with hconstant | ⟨s, has, hsc, hs, _, hvalues⟩
  · have hheightX := hconstant a le_rfl hac
    have hheightY := hconstant b hthree.1.2 hthree.2.1
    have hheightZ := hconstant c hac le_rfl
    have hYX : height y = height x := hheightY.trans hheightX.symm
    have hYZ : height y = height z := hheightY.trans hheightZ.symm
    change movingHeightKey height y < movingHeightKey height x ↔ movingHeightKey height y < movingHeightKey height z
    rw [movingHeightKey_lt_same_height height hYX, movingHeightKey_lt_same_height height hYZ]
    exact binaryAddress_mid hxy hap
  · have hheightX := hvalues a le_rfl hac
    have hheightY := hvalues b hthree.1.2 hthree.2.1
    have hheightZ := hvalues c hac le_rfl
    by_cases hall : PhaseEvolution.changingAddress color s x ∧
        PhaseEvolution.changingAddress color s y ∧ PhaseEvolution.changingAddress color s z
    · obtain ⟨px, hxEnd, hxStrip, _⟩ := F.retained_changing_near_rightEndpoint hone hbounds hs hx
        (by change s - 3 ≤ a; omega) (by change a ≤ s + 2; omega) hxColor hxRetained hall.1
      obtain ⟨py, hyEnd, hyStrip, _⟩ := F.retained_changing_near_rightEndpoint hone hbounds hs hy
        (by change s - 3 ≤ b; omega) (by change b ≤ s + 2; omega) hyColor hyRetained hall.2.1
      obtain ⟨pz, hzEnd, hzStrip, _⟩ := F.retained_changing_near_rightEndpoint hone hbounds hs hz
        (by change s - 3 ≤ c; omega) (by change c ≤ s + 2; omega) hzColor hzRetained hall.2.2
      have hsameStage := hRight x y z hxXR hx hxy hap color hyColor hzColor px py pz
        hxEnd hyEnd hzEnd hxStrip hyStrip hzStrip
      exact PhaseEvolution.principalKey_mid_same_stage color hxy hap hsameStage.1 hsameStage.2
    · have hpoint : ∀ p : ℕ, ¬ PhaseEvolution.changingAddress color s p →
          ⌊heightAtStage color (s - 1) + (binaryAddress p : ℝ)⌋ =
            ⌊heightAtStage color s + (binaryAddress p : ℝ)⌋ := by
        intro p hp
        by_contra h
        exact hp h
      have hcomparisons : (movingHeightKey height y < movingHeightKey height x ↔ binaryAddress y < binaryAddress x) ∧
          (movingHeightKey height y < movingHeightKey height z ↔ binaryAddress y < binaryAddress z) := by
        by_cases hyChanging : PhaseEvolution.changingAddress color s y
        · have hxNot : ¬ PhaseEvolution.changingAddress color s x := fun h =>
            hall (PhaseEvolution.changingAddress_reflection hs hap hyChanging (Or.inl h))
          have hzNot : ¬ PhaseEvolution.changingAddress color s z := fun h =>
            hall (PhaseEvolution.changingAddress_reflection hs hap hyChanging (Or.inr h))
          refine ⟨movingHeightKey_lt_of_floor_stable height (Or.inr ?_),
            movingHeightKey_lt_of_floor_stable height (Or.inr ?_)⟩
          · exact floor_eq_between_heights hheightY hheightX (hpoint x hxNot)
          · exact floor_eq_between_heights hheightY hheightZ (hpoint z hzNot)
        · refine ⟨movingHeightKey_lt_of_floor_stable height (Or.inl ?_),
            movingHeightKey_lt_of_floor_stable height (Or.inl ?_)⟩
          · exact floor_eq_between_heights hheightY hheightX (hpoint y hyChanging)
          · exact floor_eq_between_heights hheightY hheightZ (hpoint y hyChanging)
      change movingHeightKey height y < movingHeightKey height x ↔ movingHeightKey height y < movingHeightKey height z
      rw [hcomparisons.1, hcomparisons.2]
      exact binaryAddress_mid hxy hap

/-- Every retained principal progression has an extremal middle key on a fixed numerical tail. -/
theorem eventually_principalKey_mid : ∃ X₀ : ℕ, ∀ x y z : ℕ, X₀ ≤ x →
    x < y → x + z = 2 * y → ∀ color : PrincipalColor,
      evolution.nominalColor x = color → evolution.nominalColor y = color → evolution.nominalColor z = color →
      x ∉ evolution.transferred → y ∉ evolution.transferred → z ∉ evolution.transferred →
      (PhaseEvolution.principalKey color y < PhaseEvolution.principalKey color x ↔
        PhaseEvolution.principalKey color y < PhaseEvolution.principalKey color z) := by
  exact principalKey_mid_of_geometry evolution evolution_one_mem evolution_phase_bounds
    principal_three_stages eventually_right_neighborhood_same_stage

/-- An extremal principal key gives admissible natural ranks after translation. -/
theorem principal_permutable_of_key_mid (F : PhaseEvolution)
    (hMid : ∃ X₀ : ℕ, ∀ x y z : ℕ, X₀ ≤ x →
    x < y → x + z = 2 * y → ∀ color : PrincipalColor,
      F.nominalColor x = color → F.nominalColor y = color → F.nominalColor z = color →
      x ∉ F.transferred → y ∉ F.transferred → z ∉ F.transferred →
      (PhaseEvolution.principalKey color y < PhaseEvolution.principalKey color x ↔
        PhaseEvolution.principalKey color y < PhaseEvolution.principalKey color z)) :
    ∃ tail₀ : ℕ, ∀ tailIndex : ℕ, tail₀ ≤ tailIndex →
    Permutable (F.red tailIndex) ∧ Permutable (F.blue tailIndex) := by
  obtain ⟨X₀, hMid⟩ := hMid
  refine ⟨X₀, ?_⟩
  intro tailIndex htail
  have hcut : X₀ ≤ stageBoundary tailIndex := htail.trans stageBoundary_strictMono.le_apply
  have hMpos : 1 ≤ stageBoundary tailIndex := Nat.one_le_two_pow
  have hcolor : ∀ color : PrincipalColor, Permutable
      {n : ℕ | 1 ≤ n ∧ F.nominalColor (PhaseEvolution.liftedPoint tailIndex n) = color ∧
        PhaseEvolution.liftedPoint tailIndex n ∉ F.transferred} := by
    intro color
    let S : Set ℕ := {n | stageBoundary tailIndex ≤ n ∧ F.nominalColor n = color ∧
      n ∉ F.transferred}
    have hrank : Admissible S (keyRank S (PhaseEvolution.principalKey color)) := by
      apply admissible_keyRank (PhaseEvolution.principalKey_injective color).injOn
        (fun n _ => PhaseEvolution.principalKey_finite_predecessors S color n)
      intro x y z hx hy hz hxy hap
      exact hMid x y z (hcut.trans hx.1) hxy hap color hx.2.1 hy.2.1 hz.2.1 hx.2.2 hy.2.2 hz.2.2
    let shift := stageBoundary tailIndex - 1
    have hAffine := hrank.affine shift 1 (by decide)
    refine ⟨fun n hn => hn.1, _, hAffine.mono ?_⟩
    intro n hn
    have hpoint : shift + 1 * n = PhaseEvolution.liftedPoint tailIndex n := by
      dsimp [shift, PhaseEvolution.liftedPoint]
      omega
    change shift + 1 * n ∈ S
    rw [hpoint]
    refine ⟨?_, hn.2.1, hn.2.2⟩
    unfold PhaseEvolution.liftedPoint
    have hnpos := hn.1
    omega
  exact ⟨hcolor .red, hcolor .blue⟩
/-- Both actual principal sets admit genuine natural-valued ranks on one common tail. -/
theorem eventually_principal_permutable : ∃ tail₀ : ℕ, ∀ tailIndex : ℕ, tail₀ ≤ tailIndex →
    Permutable (evolution.red tailIndex) ∧ Permutable (evolution.blue tailIndex) := by
  exact principal_permutable_of_key_mid evolution eventually_principalKey_mid

end PhaseGrid
end Erdos197Density

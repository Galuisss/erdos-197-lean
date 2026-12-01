import Erdos197Density.HeightBoundaryFree

namespace Erdos197Density
namespace PhaseEvolution

theorem nominalColorReal_boundaryCenter (F : PhaseEvolution)
    (hbounds : ∀ k a, a ∈ F.phases k → (1 : ℚ) ≤ a ∧ a < 2)
    {k : ℕ} {a : ℚ} (ha : a ∈ F.phases k) :
    F.nominalColorReal (boundaryCenter k a) = F.nominalAt k a := by
  have haR : (1 : ℝ) ≤ a ∧ (a : ℝ) < 2 := by exact_mod_cast hbounds k a ha
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  have hcenter : (boundaryCenter k a : ℝ) = (2 : ℝ) ^ k * (a : ℝ) := by
    simp [boundaryCenter]
  have hlayer : realLayer (boundaryCenter k a) = k := by
    apply realLayer_of_bounds
    · rw [hcenter]
      nlinarith
    · rw [hcenter, pow_succ]
      nlinarith
  unfold nominalColorReal
  rw [hlayer, hcenter]
  have hphase : (2 : ℝ) ^ k * (a : ℝ) / 2 ^ k = a := by field_simp
  rw [hphase]
  exact F.nominalAtReal_ratCast k a

end PhaseEvolution

namespace PhaseGrid

theorem double_physicalBoundary {D : ℝ} (hD : evolution.physicalBoundary D) :
    evolution.physicalBoundary (2 * D) := by
  obtain ⟨k, a, ha, hD⟩ := hD
  refine ⟨k + 1, a, evolution_phases_monotone (Nat.le_succ k) ha, ?_⟩
  rw [hD, pow_succ]
  ring

theorem realLayer_stage_of_window {s : ℕ} {v : ℝ}
    (hlo : (stageBoundary (s - 5) : ℝ) ≤ v) (hhi : v < stageBoundary (s + 5)) :
    s - 5 ≤ layerStage (PhaseEvolution.realLayer v) ∧
      layerStage (PhaseEvolution.realLayer v) < s + 5 := by
  have hMone : (1 : ℝ) ≤ stageBoundary (s - 5) := by
    have hnat : 1 ≤ stageBoundary (s - 5) := Nat.one_le_two_pow
    exact_mod_cast hnat
  have hb := PhaseEvolution.realLayer_bounds (hMone.trans hlo)
  have hloPow : (2 : ℝ) ^ stageExponent (s - 5) ≤ v := by
    simpa only [stageBoundary, Nat.cast_pow, Nat.cast_ofNat] using hlo
  have hhiPow : v < (2 : ℝ) ^ stageExponent (s + 5) := by
    simpa only [stageBoundary, Nat.cast_pow, Nat.cast_ofNat] using hhi
  have hidxlo : stageExponent (s - 5) ≤ PhaseEvolution.realLayer v := by
    by_contra h
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show PhaseEvolution.realLayer v + 1 ≤ stageExponent (s - 5) by omega)
    linarith
  refine ⟨(stageExponent_le_iff_le_layerStage _ _).mp hidxlo, ?_⟩
  by_contra h
  have hidxhi := (stageExponent_le_iff_le_layerStage _ _).mpr
    (show s + 5 ≤ layerStage (PhaseEvolution.realLayer v) by omega)
  have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hidxhi
  linarith

theorem nominalColorReal_double_ne_near_height {s : ℕ} {color : PrincipalColor}
    (hs : stageOperation s = some (.increaseHeight color)) {v : ℝ}
    (hlo : (stageBoundary (s - 5) : ℝ) ≤ v) (hhi : v < stageBoundary (s + 5)) :
    evolution.nominalColorReal (2 * v) ≠ evolution.nominalColorReal v := by
  have hstage := realLayer_stage_of_window hlo hhi
  have hmono := layerStage_monotone (Nat.le_succ (PhaseEvolution.realLayer v))
  change layerStage (PhaseEvolution.realLayer v) ≤ layerStage (PhaseEvolution.realLayer v + 1) at hmono
  have hstep : layerStage (PhaseEvolution.realLayer v + 1) ≤
      layerStage (PhaseEvolution.realLayer v) + 1 := by
    rcases layerStage_succ (PhaseEvolution.realLayer v) with h | ⟨h, _⟩ <;> omega
  have hgrid₀ := evolution_phases_near_height hs (by omega : s - 20 ≤ layerStage (PhaseEvolution.realLayer v))
    (by omega : layerStage (PhaseEvolution.realLayer v) ≤ s + 19)
  have hgrid₁ := evolution_phases_near_height hs
    (by omega : s - 20 ≤ layerStage (PhaseEvolution.realLayer v + 1))
    (by omega : layerStage (PhaseEvolution.realLayer v + 1) ≤ s + 19)
  have hv : 1 ≤ v := by
    have hnat : 1 ≤ stageBoundary (s - 5) := Nat.one_le_two_pow
    have hreal : (1 : ℝ) ≤ stageBoundary (s - 5) := by exact_mod_cast hnat
    exact hreal.trans hlo
  exact evolution.nominalColorReal_double_ne_of_phases_eq hv (hgrid₁.trans hgrid₀.symm)

theorem height_upper_lower {s x y z : ℕ} {color : PrincipalColor}
    (hs : stageOperation s = some (.increaseHeight color))
    (hx : 0 < x) (hxy : x < y) (hap : x + z = 2 * y)
    (hupper : y ∈ evolution.heightPointsAt s ∨ z ∈ evolution.heightPointsAt s) :
    8 * stageBoundary (s - 4) ≤ y ∧ 8 * stageBoundary (s - 4) ≤ z := by
  have hsprop := height_stage_properties hs
  have hgap : 16 * stageBoundary (s - 4) ≤ stageBoundary (s - 3) := by
    have h := stageBoundary_gap (s - 4)
    simpa only [show s - 4 + 1 = s - 3 by omega] using h
  have hyz : y < z := by omega
  rcases hupper with hupper | hupper
  · have hbounds := evolution.operation_point_bounds (Or.inr ⟨color, hs⟩) (Or.inl hupper)
    constructor <;> omega
  · have hbounds := evolution.operation_point_bounds (Or.inr ⟨color, hs⟩) (Or.inl hupper)
    constructor <;> omega

theorem height_upper_center_lower {s n k : ℕ} {a : ℚ}
    (hn : n ∈ evolution.boundaryInterval k a) (hlow : 8 * stageBoundary (s - 4) ≤ n) :
    (4 : ℝ) * stageBoundary (s - 4) ≤ PhaseEvolution.boundaryCenter k a := by
  have hbound := (evolution.boundaryInterval_center_bounds evolution_phase_bounds hn).2
  have hlowR : (8 : ℝ) * stageBoundary (s - 4) ≤ n := by exact_mod_cast hlow
  linarith

theorem eventually_stageBoundary_sub_ge (r : ℕ) (C : ℝ) :
    ∀ᶠ s : ℕ in Filter.atTop, C ≤ (stageBoundary (s - r) : ℝ) := by
  apply Filter.eventually_atTop.mpr
  refine ⟨⌈C⌉₊ + r, ?_⟩
  intro s hs
  have hsub : ⌈C⌉₊ ≤ s - r := by omega
  have hself : s - r ≤ stageBoundary (s - r) := stageBoundary_strictMono.le_apply
  exact (Nat.le_ceil C).trans (by exact_mod_cast hsub.trans hself)

end PhaseGrid
end Erdos197Density

import Erdos197Density.NumericReflection

namespace Erdos197Density

/-- The finite reflection and stopping inequalities control the fair mark fraction. -/
theorem fair_fraction_bounds_of_cut
    {U J W T A V H L Lhalf q : ℝ}
    (hU : 0 < U) (hL : 0 < L) (hq : 0 < q)
    (hhalf : 0 ≤ Lhalf) (hhalfL : Lhalf ≤ L)
    (hUnear : |q * U - L| ≤ q)
    (hJ : Lhalf - q ≤ q * J) (hW : Lhalf - q ≤ q * W)
    (hT : 3 * T ≤ J + 3) (hA : W ≤ 3 * A)
    (hupper : V + J ≤ U + T) (hlower : 2 * A ≤ V + H) :
    let u := 2 * Lhalf / (3 * L)
    u - H / (2 * U) - 3 / U ≤ (V + H / 2) / U ∧
      (V + H / 2) / U ≤ 1 - u + H / (2 * U) + 3 / U := by
  dsimp only
  let u := 2 * Lhalf / (3 * L)
  let D := L / q
  let Dh := Lhalf / q
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 2 / 3 := by
    dsimp [u]
    apply (div_le_iff₀ (by positivity : 0 < 3 * L)).mpr
    nlinarith
  have hD : q * D = L := by dsimp [D]; field_simp
  have hDh : q * Dh = Lhalf := by dsimp [Dh]; field_simp
  have hUlo : D - 1 ≤ U := by nlinarith [(abs_le.mp hUnear).1]
  have hUhi : U ≤ D + 1 := by nlinarith [(abs_le.mp hUnear).2]
  have hJlo : Dh - 1 ≤ J := by nlinarith
  have hWlo : Dh - 1 ≤ W := by nlinarith
  have huD : u * D = 2 * Dh / 3 := by dsimp [u, D, Dh]; field_simp
  have hUlo' := mul_le_mul_of_nonneg_left hUlo hu0
  have hUhi' := mul_le_mul_of_nonneg_left hUhi hu0
  have hlo : u * U - 3 ≤ V + H := by nlinarith
  have hhi : V ≤ (1 - u) * U + 3 := by nlinarith
  constructor
  · calc
      2 * Lhalf / (3 * L) - H / (2 * U) - 3 / U = (u * U - H / 2 - 3) / U := by
        dsimp [u]
        field_simp
      _ ≤ (V + H / 2) / U := div_le_div_of_nonneg_right (by linarith) hU.le
  · calc
      (V + H / 2) / U ≤ ((1 - u) * U + H / 2 + 3) / U :=
        div_le_div_of_nonneg_right (by linarith) hU.le
      _ = 1 - 2 * Lhalf / (3 * L) + H / (2 * U) + 3 / U := by
        dsimp [u]
        field_simp

/-- The opportunity-rounding term vanishes at the reciprocal window-length rate. -/
theorem fair_fraction_bounds_of_cut_length
    {U J W T A V H L Lhalf q : ℝ}
    (hU : 0 < U) (hL : 0 < L) (hq : 0 < q) (hsize : 2 * q ≤ L)
    (hhalf : 0 ≤ Lhalf) (hhalfL : Lhalf ≤ L)
    (hUnear : |q * U - L| ≤ q)
    (hJ : Lhalf - q ≤ q * J) (hW : Lhalf - q ≤ q * W)
    (hT : 3 * T ≤ J + 3) (hA : W ≤ 3 * A)
    (hupper : V + J ≤ U + T) (hlower : 2 * A ≤ V + H) :
    let u := 2 * Lhalf / (3 * L)
    u - H / (2 * U) - 6 * q / L ≤ (V + H / 2) / U ∧
      (V + H / 2) / U ≤ 1 - u + H / (2 * U) + 6 * q / L := by
  have hb := fair_fraction_bounds_of_cut hU hL hq hhalf hhalfL hUnear hJ hW hT hA hupper hlower
  have herr : 3 / U ≤ 6 * q / L := by
    apply (div_le_div_iff₀ hU hL).mpr
    nlinarith [(abs_le.mp hUnear).1]
  dsimp only at hb ⊢
  constructor <;> linarith [hb.1, hb.2]

end Erdos197Density

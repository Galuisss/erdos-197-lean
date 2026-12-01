import Erdos197Density.Stages

namespace Erdos197Density

theorem binaryAddress_eq_of_lt {n k : ℕ} (hn : n < 2 ^ k) :
    binaryAddress n = (binaryRank k n : ℚ) / 2 ^ k := by
  exact (binaryRank_normalized (Nat.lt_size_self n) (Nat.size_le.mpr hn)).symm

theorem binaryAddress_nonneg (n : ℕ) : 0 ≤ binaryAddress n := by
  dsimp [binaryAddress]
  positivity

theorem binaryAddress_lt_one (n : ℕ) : binaryAddress n < 1 := by
  dsimp [binaryAddress]
  apply (div_lt_one (by positivity : (0 : ℚ) < 2 ^ Nat.size n)).mpr
  exact_mod_cast binaryRank_lt (Nat.size n) n

theorem binaryAddress_injective : Function.Injective binaryAddress := by
  intro x y hxy
  let k := max (Nat.size x) (Nat.size y)
  have hx : x < 2 ^ k := Nat.size_le.mp (le_max_left _ _)
  have hy : y < 2 ^ k := Nat.size_le.mp (le_max_right _ _)
  rw [binaryAddress_eq_of_lt hx, binaryAddress_eq_of_lt hy] at hxy
  have hcast : (binaryRank k x : ℚ) = binaryRank k y :=
    (div_left_inj' (by positivity : (2 : ℚ) ^ k ≠ 0)).mp hxy
  exact binaryRank_injOn k hx hy (by exact_mod_cast hcast)

/-- Every numerical three-term progression has an extremal binary address at its middle. -/
theorem binaryAddress_mid {x y z : ℕ} (hxy : x < y) (hap : x + z = 2 * y) :
    (binaryAddress y < binaryAddress x ↔ binaryAddress y < binaryAddress z) := by
  let k := Nat.size z
  have hxz : x < z := by omega
  have hyz : y < z := by omega
  have hz : z < 2 ^ k := Nat.lt_size_self z
  have hx : x < 2 ^ k := hxz.trans hz
  have hy : y < 2 ^ k := hyz.trans hz
  rw [binaryAddress_eq_of_lt hx, binaryAddress_eq_of_lt hy, binaryAddress_eq_of_lt hz]
  rw [div_lt_div_iff_of_pos_right (by positivity : (0 : ℚ) < 2 ^ k),
    div_lt_div_iff_of_pos_right (by positivity : (0 : ℚ) < 2 ^ k)]
  exact_mod_cast binaryRank_mid k x y z hx hy hz hxy hap

/-- The first `k` address digits are precisely the reversed lowest `k` integer bits. -/
theorem floor_scaled_binaryAddress (k n : ℕ) :
    ⌊(2 : ℚ) ^ k * binaryAddress n⌋₊ = binaryRank k n := by
  let l := Nat.size n
  have hbound : n < 2 ^ (k + l) :=
    Nat.size_le.mp (by dsimp [l]; omega)
  have hdecomp : (2 : ℚ) ^ k * binaryAddress n =
      (binaryRank k n : ℚ) + (binaryRank l (n / 2 ^ k) : ℚ) / 2 ^ l := by
    rw [binaryAddress_eq_of_lt hbound, binaryRank_add,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    field_simp
  have htail0 : (0 : ℚ) ≤ (binaryRank l (n / 2 ^ k) : ℚ) / 2 ^ l := by positivity
  have htail1 : (binaryRank l (n / 2 ^ k) : ℚ) / 2 ^ l < 1 := by
    apply (div_lt_one (by positivity : (0 : ℚ) < 2 ^ l)).mpr
    exact_mod_cast binaryRank_lt l (n / 2 ^ k)
  have hn0 := binaryAddress_nonneg n
  apply (Nat.floor_eq_iff (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ k * binaryAddress n)).mpr
  rw [hdecomp]
  constructor <;> linarith

end Erdos197Density

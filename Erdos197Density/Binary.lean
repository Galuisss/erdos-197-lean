import Erdos197Density.Basic

namespace Erdos197Density

/-- Reverse the lowest `k` bits, so the least significant bit has highest priority. -/
def binaryRank : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 * 2 ^ k + binaryRank k (n / 2)

theorem binaryRank_lt (k n : ℕ) : binaryRank k n < 2 ^ k := by
  induction k generalizing n with
  | zero => simp [binaryRank]
  | succ k ih =>
    have h := ih (n / 2)
    have hm := Nat.mod_lt n (by decide : 0 < 2)
    simp only [binaryRank, pow_succ]
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hn | hn
    · simp only [hn, zero_mul, zero_add]
      omega
    · simp only [hn, one_mul]
      omega

theorem binaryRank_injOn (k : ℕ) :
    Set.InjOn (binaryRank k) (Set.Iio (2 ^ k)) := by
  induction k with
  | zero =>
    intro x hx y hy _
    simp only [Set.mem_Iio, pow_zero] at hx hy
    omega
  | succ k ih =>
    intro x hx y hy hxy
    have hx' : x / 2 < 2 ^ k := by
      simp only [Set.mem_Iio, pow_succ] at hx
      omega
    have hy' : y / 2 < 2 ^ k := by
      simp only [Set.mem_Iio, pow_succ] at hy
      omega
    have hrx := binaryRank_lt k (x / 2)
    have hry := binaryRank_lt k (y / 2)
    have hmx := Nat.mod_lt x (by decide : 0 < 2)
    have hmy := Nat.mod_lt y (by decide : 0 < 2)
    simp only [binaryRank] at hxy
    have hm : x % 2 = y % 2 := by
      rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hx0 | hx1 <;>
        rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with hy0 | hy1 <;>
        simp_all only [zero_mul, one_mul, zero_add] <;> omega
    rw [hm] at hxy
    have hd : x / 2 = y / 2 := ih hx' hy' (by omega)
    omega

/-- At differing low bits, that bit determines the comparison. -/
theorem binaryRank_lt_of_mod_ne (k x y : ℕ) (h : x % 2 ≠ y % 2) :
    (binaryRank (k + 1) x < binaryRank (k + 1) y ↔ x % 2 < y % 2) := by
  have hx := binaryRank_lt k (x / 2)
  have hy := binaryRank_lt k (y / 2)
  have hmx := Nat.mod_lt x (by decide : 0 < 2)
  have hmy := Nat.mod_lt y (by decide : 0 < 2)
  simp only [binaryRank]
  rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hx0 | hx1 <;>
    rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with hy0 | hy1 <;>
    simp_all only [zero_mul, one_mul, zero_add] <;> omega

/-- The middle term of a progression is an extremum in the binary order. -/
theorem binaryRank_mid (k x y z : ℕ) (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (hz : z < 2 ^ k) (hxy : x < y) (hap : x + z = 2 * y) :
    (binaryRank k y < binaryRank k x ↔ binaryRank k y < binaryRank k z) := by
  induction k generalizing x y z with
  | zero => simp only [pow_zero] at hx hy hz; omega
  | succ k ih =>
    have hxz : x % 2 = z % 2 := by omega
    by_cases hpar : y % 2 = x % 2
    · have hx' : x / 2 < 2 ^ k := by rw [pow_succ] at hx; omega
      have hy' : y / 2 < 2 ^ k := by rw [pow_succ] at hy; omega
      have hz' : z / 2 < 2 ^ k := by rw [pow_succ] at hz; omega
      have hxy' : x / 2 < y / 2 := by omega
      have hap' : x / 2 + z / 2 = 2 * (y / 2) := by omega
      simpa only [binaryRank, hpar, hxz, Nat.add_lt_add_iff_left] using
        ih (x / 2) (y / 2) (z / 2) hx' hy' hz' hxy' hap'
    · rw [binaryRank_lt_of_mod_ne k y x hpar,
        binaryRank_lt_of_mod_ne k y z (by omega), hxz]

theorem binaryRank_admissible (k : ℕ) :
    Admissible (Set.Iio (2 ^ k)) (binaryRank k) :=
  ⟨binaryRank_injOn k, fun x y z hx hy hz hxy hap =>
    binaryRank_mid k x y z hx hy hz hxy hap⟩

theorem finite_admissible (S : Finset ℕ) : ∃ rank, Admissible (S : Set ℕ) rank := by
  let k := S.sup id + 1
  have hbound : ∀ n ∈ S, n < 2 ^ k := by
    intro n hn
    have hns : n ≤ S.sup id := Finset.le_sup (f := id) hn
    exact lt_trans (by omega : n < k) (Nat.lt_two_pow_self (n := k))
  exact ⟨binaryRank k, ⟨fun x hx y hy h =>
    binaryRank_injOn k (hbound x hx) (hbound y hy) h,
    fun x y z hx hy hz hxy hap =>
      binaryRank_mid k x y z (hbound x hx) (hbound y hy) (hbound z hz) hxy hap⟩⟩

theorem finite_permutable (S : Set ℕ) (hS : S.Finite) (hpos : S ⊆ Positives) :
    Permutable S := by
  classical
  obtain ⟨rank, hrank⟩ := finite_admissible hS.toFinset
  exact ⟨hpos, rank, by simpa only [Set.Finite.coe_toFinset] using hrank⟩

/-- Adding a leading zero bit doubles the reversed-bit numerator. -/
theorem binaryRank_succ_of_lt (k n : ℕ) (hn : n < 2 ^ k) :
    binaryRank (k + 1) n = 2 * binaryRank k n := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    simp [hn0, binaryRank]
  | succ k ih =>
    have hn' : n / 2 < 2 ^ k := by rw [pow_succ] at hn; omega
    change n % 2 * 2 ^ (k + 1) + binaryRank (k + 1) (n / 2) =
      2 * (n % 2 * 2 ^ k + binaryRank k (n / 2))
    rw [ih (n / 2) hn', pow_succ]
    ring

/-- The normalized reversed-bit numerator is independent of the chosen bit length. -/
theorem binaryRank_normalized {k l n : ℕ} (hn : n < 2 ^ k) (hkl : k ≤ l) :
    (binaryRank l n : ℚ) / 2 ^ l = (binaryRank k n : ℚ) / 2 ^ k := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hkl ih =>
    have hnl : n < 2 ^ l := hn.trans_le (Nat.pow_le_pow_right (by decide) hkl)
    rw [binaryRank_succ_of_lt l n hnl, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    convert ih using 1
    field_simp

theorem binaryRank_mod (k n : ℕ) : binaryRank k n = binaryRank k (n % 2 ^ k) := by
  induction k generalizing n with
  | zero => simp [binaryRank]
  | succ k ih =>
    change n % 2 * 2 ^ k + binaryRank k (n / 2) =
      (n % 2 ^ (k + 1)) % 2 * 2 ^ k + binaryRank k (n % 2 ^ (k + 1) / 2)
    rw [pow_succ', Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd n (dvd_mul_right 2 (2 ^ k)), ← ih]

theorem binaryRank_add (k l n : ℕ) :
    binaryRank (k + l) n = 2 ^ l * binaryRank k n + binaryRank l (n / 2 ^ k) := by
  induction k generalizing n with
  | zero => simp [binaryRank]
  | succ k ih =>
    rw [show k + 1 + l = (k + l) + 1 by omega]
    change n % 2 * 2 ^ (k + l) + binaryRank (k + l) (n / 2) =
      2 ^ l * (n % 2 * 2 ^ k + binaryRank k (n / 2)) +
        binaryRank l (n / 2 ^ (k + 1))
    rw [ih, Nat.div_div_eq_div_mul, pow_succ', pow_add]
    ring

end Erdos197Density

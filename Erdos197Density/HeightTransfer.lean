import Erdos197Density.BinaryAddress

namespace Erdos197Density

private theorem int_div_step {q : ℤ} (hq : 0 < q) (w : ℤ) :
    w / q ≠ (w + 1) / q ↔ w % q = q - 1 := by
  have hrem0 := Int.emod_nonneg w (ne_of_gt hq)
  have hremq := Int.emod_lt_of_pos w hq
  have hdecomp := Int.emod_add_ediv_mul w q
  by_cases hrem : w % q = q - 1
  · have hnext : (w + 1) / q = w / q + 1 := by
      apply (Int.ediv_eq_iff_of_pos hq).mpr
      constructor <;> nlinarith
    rw [hnext]
    omega
  · have hsame : (w + 1) / q = w / q := by
      apply (Int.ediv_eq_iff_of_pos hq).mpr
      have hrem' : w % q + 1 < q := by omega
      constructor <;> nlinarith
    simp [hsame, hrem]

/-- A height increase of one grid unit changes one address class modulo the grid size. -/
theorem floor_height_step_iff {q : ℕ} (hq : 0 < q) {a t : ℝ} {m : ℤ}
    (ha : (q : ℝ) * a = m) :
    ⌊a + t⌋ ≠ ⌊a + 1 / (q : ℝ) + t⌋ ↔
      (m + ⌊(q : ℝ) * t⌋) % (q : ℤ) = (q : ℤ) - 1 := by
  have hqR : (q : ℝ) ≠ 0 := by positivity
  have hold : ⌊a + t⌋ = (m + ⌊(q : ℝ) * t⌋) / (q : ℤ) := by
    calc
      ⌊a + t⌋ = ⌊((m : ℝ) + (q : ℝ) * t) / q⌋ := by
        congr 1
        apply (eq_div_iff hqR).mpr
        nlinarith
      _ = ⌊(m : ℝ) + (q : ℝ) * t⌋ / (q : ℤ) := Int.floor_div_natCast _ q
      _ = (m + ⌊(q : ℝ) * t⌋) / (q : ℤ) := by rw [Int.floor_intCast_add]
  have hnew : ⌊a + 1 / (q : ℝ) + t⌋ =
      (m + ⌊(q : ℝ) * t⌋ + 1) / (q : ℤ) := by
    calc
      ⌊a + 1 / (q : ℝ) + t⌋ = ⌊((m + 1 : ℤ) + (q : ℝ) * t) / q⌋ := by
        congr 1
        apply (eq_div_iff hqR).mpr
        push_cast
        field_simp
        nlinarith
      _ = ⌊((m + 1 : ℤ) : ℝ) + (q : ℝ) * t⌋ / (q : ℤ) :=
        Int.floor_div_natCast _ q
      _ = (m + ⌊(q : ℝ) * t⌋ + 1) / (q : ℤ) := by
        rw [Int.floor_intCast_add]
        congr 1
        omega
  rw [hold, hnew]
  exact int_div_step (by exact_mod_cast hq) _

private theorem int_mod_cancel {q : ℤ} (hq : 0 < q) (m i : ℤ)
    (hi0 : 0 ≤ i) (hiq : i < q) :
    (m + i) % q = q - 1 ↔ i = (q - 1 - m) % q := by
  have hlast : (q - 1) % q = q - 1 := Int.emod_eq_of_lt (by omega) (by omega)
  have hi : i % q = i := Int.emod_eq_of_lt hi0 hiq
  constructor
  · intro h
    have hmod : m + i ≡ q - 1 [ZMOD q] := by
      change (m + i) % q = (q - 1) % q
      rw [hlast]
      exact h
    have hsub := hmod.sub (Int.ModEq.refl m)
    have hsub' : i ≡ q - 1 - m [ZMOD q] := by simpa using hsub
    simpa only [Int.ModEq, hi] using hsub'
  · intro h
    have hmod : i ≡ q - 1 - m [ZMOD q] := by
      change i % q = (q - 1 - m) % q
      rw [hi]
      exact h
    have hadd := hmod.add_left m
    have hadd' : m + i ≡ q - 1 [ZMOD q] := by
      convert hadd using 1
      omega
    simpa only [Int.ModEq, hlast] using hadd'

theorem floor_scaled_binaryAddress_real (k n : ℕ) :
    ⌊(2 : ℝ) ^ k * (binaryAddress n : ℝ)⌋ = (binaryRank k n : ℤ) := by
  have hcast : (2 : ℝ) ^ k * (binaryAddress n : ℝ) =
      (((2 : ℚ) ^ k * binaryAddress n : ℚ) : ℝ) := by push_cast; rfl
  rw [hcast, Rat.floor_cast,
    ← Int.natCast_floor_eq_floor (show (0 : ℚ) ≤ 2 ^ k * binaryAddress n from
      mul_nonneg (by positivity) (binaryAddress_nonneg n)), floor_scaled_binaryAddress]

/-- The addresses moved by one dyadic height increase form precisely one residue class. -/
theorem height_step_single_residue (k : ℕ) (a : ℝ)
    (ha : ∃ m : ℤ, (2 : ℝ) ^ k * a = m) :
    ∃ r : ℕ, r < 2 ^ k ∧ ∀ n : ℕ,
      (⌊a + (binaryAddress n : ℝ)⌋ ≠
        ⌊a + 1 / (2 : ℝ) ^ k + (binaryAddress n : ℝ)⌋ ↔ n % 2 ^ k = r) := by
  obtain ⟨m, hm⟩ := ha
  let q : ℕ := 2 ^ k
  have hq : 0 < q := by dsimp [q]; positivity
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  let i : ℤ := ((q : ℤ) - 1 - m) % q
  have hi0 : 0 ≤ i := Int.emod_nonneg _ (ne_of_gt hqZ)
  have hiq : i < q := Int.emod_lt_of_pos _ hqZ
  have hiNat : i.toNat < q := by omega
  let f : Fin q → Fin q := fun r => ⟨binaryRank k r, binaryRank_lt k r⟩
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun r s hrs => Fin.ext (binaryRank_injOn k r.2 s.2 (congrArg Fin.val hrs)), rfl⟩
  obtain ⟨r, hr⟩ := hf.surjective ⟨i.toNat, hiNat⟩
  have hrank : binaryRank k r = i.toNat := congrArg Fin.val hr
  refine ⟨r, r.2, ?_⟩
  intro n
  have hmain : (⌊a + (binaryAddress n : ℝ)⌋ ≠
      ⌊a + 1 / (2 : ℝ) ^ k + (binaryAddress n : ℝ)⌋) ↔
      binaryRank k n = i.toNat := by
    have hm' : (q : ℝ) * a = m := by simpa [q] using hm
    have hstep := floor_height_step_iff hq (t := (binaryAddress n : ℝ)) hm'
    simp only [q, Nat.cast_pow, Nat.cast_ofNat, floor_scaled_binaryAddress_real] at hstep
    rw [hstep, int_mod_cancel (by exact_mod_cast hq)
      m (binaryRank k n) (by positivity) (by exact_mod_cast binaryRank_lt k n)]
    change (binaryRank k n : ℤ) = i ↔ binaryRank k n = i.toNat
    omega
  rw [hmain, ← hrank, binaryRank_mod k n]
  constructor
  · exact binaryRank_injOn k (Nat.mod_lt n hq) r.2
  · exact congrArg (binaryRank k)

end Erdos197Density

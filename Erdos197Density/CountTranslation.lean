import Erdos197Density.TranslationBounds
import Erdos197Density.Residues

namespace Erdos197Density

open Classical

private theorem translate_ratio_bound (shift X : ℕ) (hX : 2 ≤ X) :
    ((X + shift : ℕ) : ℝ) / Real.log (X + shift : ℕ) ≤
      ((shift : ℝ) + 1) * ((X : ℝ) / Real.log X) := by
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hXY : (X : ℝ) ≤ (X + shift : ℕ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) shift]
  have hlogle := Real.log_le_log hXp hXY
  have hnum : ((X + shift : ℕ) : ℝ) ≤ ((shift : ℝ) + 1) * X := by
    have hXone : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) shift]
  calc
    _ ≤ ((X + shift : ℕ) : ℝ) / Real.log X :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlog hlogle
    _ ≤ (((shift : ℝ) + 1) * X) / Real.log X := div_le_div_of_nonneg_right hnum hlog.le
    _ = _ := by ring

private theorem log_translate_bound (shift X : ℕ) (hX : 2 ≤ X) :
    Real.log (X + shift : ℕ) ≤ ((shift : ℝ) + 1) * Real.log X := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hYpos : (0 : ℝ) < (X + shift : ℕ) := by exact_mod_cast (by omega : 0 < X + shift)
  have hsp : shift + 1 ≤ 2 ^ shift := Nat.lt_two_pow_self
  have hpow : (shift : ℝ) + 1 ≤ (2 : ℝ) ^ shift := by exact_mod_cast hsp
  have hXone : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hXY : ((X + shift : ℕ) : ℝ) ≤ (2 : ℝ) ^ shift * X := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) shift]
  have hlog := Real.log_le_log hYpos hXY
  rw [Real.log_mul (by positivity : (2 : ℝ) ^ shift ≠ 0) hXpos.ne', Real.log_pow] at hlog
  have hl2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  nlinarith [Nat.cast_nonneg (α := ℝ) shift]

private theorem one_le_div_log (X : ℕ) (hX : 2 ≤ X) : 1 ≤ (X : ℝ) / Real.log X := by
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  exact (le_div_iff₀ hlog).mpr (by linarith [Real.log_le_sub_one_of_pos hXp])

theorem HalfCountEstimate.translate {S : Set ℕ} (h : HalfCountEstimate S) (shift : ℕ) :
    HalfCountEstimate (translateToPositive S shift) := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨C * ((shift : ℝ) + 1) + shift + 1, by positivity, ?_⟩
  intro X hX
  have hY : 2 ≤ X + shift := by omega
  have hmain := hbound (X + shift) hY
  have hsplit : (count S (X + shift) : ℝ) =
      count S shift + count (translateToPositive S shift) X := by
    exact_mod_cast count_translate_add S shift X
  have hinit : |(count S shift : ℝ) - (shift : ℝ) / 2| ≤ shift := by
    have hle : (count S shift : ℝ) ≤ shift := by exact_mod_cast count_le S shift
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (count S shift)], by linarith⟩
  have herror : |(count (translateToPositive S shift) X : ℝ) - (X : ℝ) / 2| ≤
      |(count S (X + shift) : ℝ) - ((X + shift : ℕ) : ℝ) / 2| + shift := by
    calc
      _ = |((count S (X + shift) : ℝ) - ((X + shift : ℕ) : ℝ) / 2) +
          (-((count S shift : ℝ) - (shift : ℝ) / 2))| := by rw [hsplit]; push_cast; congr 1; ring
      _ ≤ _ := by
        have htri := abs_add_le ((count S (X + shift) : ℝ) - ((X + shift : ℕ) : ℝ) / 2)
          (-((count S shift : ℝ) - (shift : ℝ) / 2))
        rw [abs_neg] at htri
        linarith
  have hratio := translate_ratio_bound shift X hX
  have hbudget := mul_le_mul_of_nonneg_left (one_le_div_log X hX) (Nat.cast_nonneg (α := ℝ) shift)
  have hrpos : 0 ≤ (X : ℝ) / Real.log X := (zero_le_one.trans (one_le_div_log X hX))
  nlinarith [mul_le_mul_of_nonneg_left hratio hC.le]

theorem SparseCountEstimate.translate {S : Set ℕ} (h : SparseCountEstimate S) (shift : ℕ) :
    SparseCountEstimate (translateToPositive S shift) := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨C * ((shift : ℝ) + 1), by positivity, ?_⟩
  intro X hX
  have hle : (count (translateToPositive S shift) X : ℝ) ≤ count S (X + shift) := by
    exact_mod_cast (by have := count_translate_add S shift X; omega :
      count (translateToPositive S shift) X ≤ count S (X + shift))
  have hmain := hbound (X + shift) (by omega)
  have hratio := mul_le_mul_of_nonneg_left (translate_ratio_bound shift X hX) hC.le
  calc
    _ ≤ C * (((X + shift : ℕ) : ℝ) / Real.log (X + shift : ℕ)) := hle.trans hmain
    _ ≤ _ := by convert hratio using 1; ring

theorem residueCount_translate_add (S : Set ℕ) (shift X d a : ℕ) :
    residueCount S (X + shift) d (a + shift) = residueCount S shift d (a + shift) +
      residueCount (translateToPositive S shift) X d a := by
  let T : Set ℕ := {n ∈ S | n % d = (a + shift) % d}
  have hsets : translateToPositive T shift = {n ∈ translateToPositive S shift | n % d = a % d} := by
    ext n
    have hmod : (n + shift) % d = (a + shift) % d ↔ n % d = a % d := by
      exact Nat.ModEq.add_iff_right (show Nat.ModEq d shift shift from rfl)
    simp only [translateToPositive, T, Set.mem_ofPred_eq, hmod]
    tauto
  have h := count_translate_add T shift X
  rw [hsets] at h
  exact h

theorem OddResidueEstimate.translate {S : Set ℕ} (h : OddResidueEstimate S) (shift : ℕ) :
    OddResidueEstimate (translateToPositive S shift) := by
  obtain ⟨C, hC, hbound⟩ := h
  let Q : ℝ := ((shift : ℝ) + 1) ^ 2
  let D : ℝ := C * Q + (shift : ℝ) / (Real.log 2) ^ 2 + 1
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro X d a hX hd
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd.pos
  have hlX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hY : 2 ≤ X + shift := by omega
  have hmain := hbound (X + shift) d (a + shift) hY hd
  have hsplit : (residueCount S (X + shift) d (a + shift) : ℝ) =
      residueCount S shift d (a + shift) + residueCount (translateToPositive S shift) X d a := by
    exact_mod_cast residueCount_translate_add S shift X d a
  have hinit : |(residueCount S shift d (a + shift) : ℝ) - (shift : ℝ) / (2 * d)| ≤ shift := by
    have hle : (residueCount S shift d (a + shift) : ℝ) ≤ shift := by
      exact_mod_cast count_le {n ∈ S | n % d = (a + shift) % d} shift
    have ht0 : (0 : ℝ) ≤ (shift : ℝ) / (2 * d) := by positivity
    have ht1 : (shift : ℝ) / (2 * d) ≤ shift := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) shift]
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (residueCount S shift d (a + shift))], by linarith⟩
  have herror : |(residueCount (translateToPositive S shift) X d a : ℝ) - (X : ℝ) / (2 * d)| ≤
      |(residueCount S (X + shift) d (a + shift) : ℝ) - ((X + shift : ℕ) : ℝ) / (2 * d)| + shift := by
    calc
      _ = |((residueCount S (X + shift) d (a + shift) : ℝ) - ((X + shift : ℕ) : ℝ) / (2 * d)) +
          (-((residueCount S shift d (a + shift) : ℝ) - (shift : ℝ) / (2 * d)))| := by
        rw [hsplit]; push_cast; congr 1; ring
      _ ≤ _ := by
        have htri := abs_add_le
          ((residueCount S (X + shift) d (a + shift) : ℝ) - ((X + shift : ℕ) : ℝ) / (2 * d))
          (-((residueCount S shift d (a + shift) : ℝ) - (shift : ℝ) / (2 * d)))
        rw [abs_neg] at htri
        linarith
  have hratio := div_le_div_of_nonneg_right (translate_ratio_bound shift X hX)
    (show (0 : ℝ) ≤ d from Nat.cast_nonneg _)
  have hratio' : ((X + shift : ℕ) : ℝ) / ((d : ℝ) * Real.log (X + shift : ℕ)) ≤
      Q * ((X : ℝ) / ((d : ℝ) * Real.log X)) := by
    have hcoef : (shift : ℝ) + 1 ≤ Q := by dsimp [Q]; nlinarith [Nat.cast_nonneg (α := ℝ) shift]
    calc
      _ = ((((X + shift : ℕ) : ℝ) / Real.log (X + shift : ℕ))) / d := by ring
      _ ≤ (((shift : ℝ) + 1) * ((X : ℝ) / Real.log X)) / d := hratio
      _ = ((shift : ℝ) + 1) * ((X : ℝ) / ((d : ℝ) * Real.log X)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)
  have hlog0 : 0 ≤ Real.log (X + shift : ℕ) := (Real.log_pos (by exact_mod_cast (by omega : 1 < X + shift))).le
  have hlog := log_translate_bound shift X hX
  have hsq : (Real.log (X + shift : ℕ)) ^ 2 ≤ Q * (Real.log X) ^ 2 := by
    have hpow := pow_le_pow_left₀ hlog0 hlog 2
    simpa only [mul_pow, Q] using hpow
  have hl2le := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ X by exact_mod_cast hX)
  have hshift : (shift : ℝ) ≤ ((shift : ℝ) / (Real.log 2) ^ 2) * (Real.log X) ^ 2 := by
    have hp := pow_le_pow_left₀ hl2.le hl2le 2
    have hm := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ (shift : ℝ) / (Real.log 2) ^ 2 by positivity)
    have heq : (shift : ℝ) / (Real.log 2) ^ 2 * (Real.log 2) ^ 2 = shift := by field_simp
    rwa [heq] at hm
  have hsum := add_le_add hratio' hsq
  have hsum' := mul_le_mul_of_nonneg_left hsum hC.le
  have hfirst : 0 ≤ (X : ℝ) / ((d : ℝ) * Real.log X) := by positivity
  have hsecond := sq_nonneg (Real.log (X : ℝ))
  have hcoef : 0 ≤ (shift : ℝ) / (Real.log 2) ^ 2 := by positivity
  have hcross := mul_nonneg hcoef hfirst
  dsimp [D]
  nlinarith

end Erdos197Density

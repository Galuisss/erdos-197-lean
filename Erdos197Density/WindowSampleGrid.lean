import Erdos197Density.WindowAffineGeometry
import Erdos197Density.WindowJointCells

namespace Erdos197Density.WindowAffineGeometry

open MeasureTheory Set
noncomputable section
open Classical

def samplePairs (N : ℕ) (ratio A B C D : ℝ) : Finset (ℕ × ℕ) :=
  let K := ⌊(N : ℝ) * ratio⌋₊ + 1
  ((Finset.range K).product (Finset.range K)).filter
    (fun p => ((p.1 : ℝ) / N, (p.2 : ℝ) / N) ∈ Ico A B ×ˢ Ico C D)

theorem mem_samplePairs_iff {N : ℕ} (hN : 0 < N) {ratio A B C D : ℝ}
    (hB : B ≤ ratio) (hD : D ≤ ratio) (p : ℕ × ℕ) :
    p ∈ samplePairs N ratio A B C D ↔
      ((p.1 : ℝ) / N, (p.2 : ℝ) / N) ∈ Ico A B ×ˢ Ico C D := by
  constructor
  · intro hp
    exact (Finset.mem_filter.mp hp).2
  · intro hp
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hx : p.1 ≤ ⌊(N : ℝ) * ratio⌋₊ := by
      apply Nat.le_floor
      have hh := (div_le_iff₀ hNR).mp (hp.1.2.le.trans hB)
      nlinarith
    have hd : p.2 ≤ ⌊(N : ℝ) * ratio⌋₊ := by
      apply Nat.le_floor
      have hh := (div_le_iff₀ hNR).mp (hp.2.2.le.trans hD)
      nlinarith
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ?_, hp⟩
    exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

theorem mem_residueGridPairs_iff {N q r : ℕ} (hN : 0 < N) (hq : 0 < q)
    {ratio : ℝ} {E : Set (ℝ × ℝ)}
    (hsafe : E ⊆ Icc (1 : ℝ) ratio ×ˢ Icc 1 ratio) (p : ℕ × ℕ) :
    p ∈ residueGridPairs N q r ratio E ↔ residueGridPoint N q r p ∈ E := by
  constructor
  · intro hp
    exact (Finset.mem_filter.mp hp).2
  · intro hp
    have hz := hsafe hp
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hx : p.1 ≤ ⌊(N : ℝ) * ratio / q⌋₊ := by
      apply Nat.le_floor
      apply (le_div_iff₀ hqR).mpr
      have hh := (div_le_iff₀ hNR).mp hz.1.2
      push_cast at hh
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    have hy : p.2 ≤ ⌊(N : ℝ) * ratio / q⌋₊ := by
      apply Nat.le_floor
      apply (le_div_iff₀ hqR).mpr
      have hh := (div_le_iff₀ hNR).mp hz.2.2
      push_cast at hh
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ?_, hp⟩
    exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

private def sampleToGrid (j q : ℕ) (hq : 0 < q) (p : ℕ × ℕ) :
    (_r : Fin q) × (ℕ × ℕ) :=
  ⟨⟨(p.1 + j * p.2) % q, Nat.mod_lt _ hq⟩,
    ((p.1 + j * p.2) / q, (p.1 + (j + q) * p.2) / q)⟩

private def gridToSample (j q : ℕ) (z : (_r : Fin q) × (ℕ × ℕ)) : ℕ × ℕ :=
  (q * z.2.1 + z.1.val - j * (z.2.2 - z.2.1), z.2.2 - z.2.1)

private theorem sampleToGrid_entries (j q : ℕ) (hq : 0 < q) (p : ℕ × ℕ) :
    q * (sampleToGrid j q hq p).2.1 + (sampleToGrid j q hq p).1.val = p.1 + j * p.2 ∧
      q * (sampleToGrid j q hq p).2.2 + (sampleToGrid j q hq p).1.val = p.1 + (j + q) * p.2 := by
  have hdiff : p.1 + (j + q) * p.2 = (p.1 + j * p.2) + q * p.2 := by ring
  have hmod : (p.1 + (j + q) * p.2) % q = (p.1 + j * p.2) % q := by
    rw [hdiff, Nat.add_mul_mod_self_left]
  dsimp only [sampleToGrid]
  constructor
  · exact Nat.div_add_mod _ _
  · simpa only [hmod] using (Nat.div_add_mod (p.1 + (j + q) * p.2) q)

private theorem gridToSample_sampleToGrid (j q : ℕ) (hq : 0 < q) (p : ℕ × ℕ) :
    gridToSample j q (sampleToGrid j q hq p) = p := by
  have hdiff : p.1 + (j + q) * p.2 = (p.1 + j * p.2) + q * p.2 := by ring
  dsimp only [gridToSample, sampleToGrid]
  rw [hdiff, Nat.add_mul_div_left _ _ hq, Nat.add_sub_cancel_left, Nat.div_add_mod]
  simp

private theorem sampleToGrid_gridToSample (j q : ℕ) (hq : 0 < q)
    (z : (_r : Fin q) × (ℕ × ℕ)) (hab : z.2.1 ≤ z.2.2)
    (hx : j * (z.2.2 - z.2.1) ≤ q * z.2.1 + z.1.val) :
    sampleToGrid j q hq (gridToSample j q z) = z := by
  have hleft : (gridToSample j q z).1 + j * (gridToSample j q z).2 = q * z.2.1 + z.1.val :=
    Nat.sub_add_cancel hx
  have hright : (gridToSample j q z).1 + (j + q) * (gridToSample j q z).2 = q * z.2.2 + z.1.val := by
    have hd := Nat.sub_add_cancel hab
    dsimp only [gridToSample] at hleft ⊢
    nlinarith
  have hmod : ((gridToSample j q z).1 + j * (gridToSample j q z).2) % q = z.1.val := by
    simp only [hleft, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_eq_of_lt z.1.isLt]
  have hdiv₁ : ((gridToSample j q z).1 + j * (gridToSample j q z).2) / q = z.2.1 := by
    exact ((Nat.div_mod_unique hq).mpr ⟨by omega, z.1.isLt⟩).1
  have hdiv₂ : ((gridToSample j q z).1 + (j + q) * (gridToSample j q z).2) / q = z.2.2 := by
    exact ((Nat.div_mod_unique hq).mpr ⟨by omega, z.1.isLt⟩).1
  apply Sigma.ext
  · exact Fin.ext hmod
  · dsimp only [sampleToGrid]
    cases z
    simp only [heq_eq_eq]
    exact Prod.ext hdiv₁ hdiv₂

private theorem residueGridPoint_sampleToGrid (N j q : ℕ) (hq : 0 < q) (p : ℕ × ℕ) :
    residueGridPoint N q (sampleToGrid j q hq p).1.val (sampleToGrid j q hq p).2 =
      pairMap j (j + q) ((p.1 : ℝ) / N, (p.2 : ℝ) / N) := by
  have he := sampleToGrid_entries j q hq p
  change (((q * (sampleToGrid j q hq p).2.1 + (sampleToGrid j q hq p).1.val : ℕ) : ℝ) / N,
    ((q * (sampleToGrid j q hq p).2.2 + (sampleToGrid j q hq p).1.val : ℕ) : ℝ) / N) = _
  rw [he.1, he.2, pairMap_apply]
  push_cast
  apply Prod.ext <;> dsimp <;> ring

/-- Sampling progressions is the same as sampling two entries in a common residue class. -/
theorem sum_samplePairs_eq_sum_residueGridPairs {N j k : ℕ} (hN : 0 < N) (hjk : j < k)
    {ratio A B C D : ℝ} (hA : 0 ≤ A) (hC : 0 < C) (hB : B ≤ ratio) (hD : D ≤ ratio)
    (hsafe : region j k hjk A B C D ⊆ Icc (1 : ℝ) ratio ×ˢ Icc 1 ratio)
    (F : ℕ × ℕ → ℝ) :
    ∑ p ∈ samplePairs N ratio A B C D, F (p.1 + j * p.2, p.1 + k * p.2) =
      ∑ r : Fin (k - j), ∑ p ∈ residueGridPairs N (k - j) r ratio (region j k hjk A B C D),
        F ((k - j) * p.1 + r, (k - j) * p.2 + r) := by
  let q := k - j
  have hq : 0 < q := Nat.sub_pos_of_lt hjk
  have hk : j + q = k := Nat.add_sub_of_le hjk.le
  let E := region j k hjk A B C D
  let S := samplePairs N ratio A B C D
  let T := Finset.univ.sigma (fun r : Fin q => residueGridPairs N q r ratio E)
  have hi : ∀ p ∈ S, sampleToGrid j q hq p ∈ T := by
    intro p hp
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    apply (mem_residueGridPairs_iff hN hq hsafe _).mpr
    have hrect := (mem_samplePairs_iff hN hB hD p).mp hp
    have hpoint := residueGridPoint_sampleToGrid N j q hq p
    rw [hk] at hpoint
    refine ⟨((p.1 : ℝ) / N, (p.2 : ℝ) / N), hrect, ?_⟩
    simpa only [pairEquiv_apply, pairMap_apply] using hpoint.symm
  have hrecover : ∀ z ∈ T, z.2.1 < z.2.2 ∧
      j * (z.2.2 - z.2.1) ≤ q * z.2.1 + z.1.val ∧
      ((gridToSample j q z).1 : ℝ) / N ∈ Ico A B ∧
      ((gridToSample j q z).2 : ℝ) / N ∈ Ico C D := by
    intro z hz
    have hp := (Finset.mem_sigma.mp hz).2
    have hpE := (mem_residueGridPairs_iff hN hq hsafe z.2).mp hp
    obtain ⟨hab, hx, _, _, hrect⟩ := recover_nat_of_mem_region hjk hN hA hC hpE
    exact ⟨hab, hx, hrect⟩
  have hj : ∀ z ∈ T, gridToSample j q z ∈ S := by
    intro z hz
    exact (mem_samplePairs_iff hN hB hD _).mpr (hrecover z hz).2.2
  calc
    _ = ∑ z ∈ T, F (q * z.2.1 + z.1.val, q * z.2.2 + z.1.val) := by
      apply Finset.sum_bij' (fun p _ => sampleToGrid j q hq p) (fun z _ => gridToSample j q z) hi hj
      · intro p hp
        exact gridToSample_sampleToGrid j q hq p
      · intro z hz
        exact sampleToGrid_gridToSample j q hq z (hrecover z hz).1.le (hrecover z hz).2.1
      · intro p hp
        have he := sampleToGrid_entries j q hq p
        rw [he.1, he.2, hk]
    _ = _ := by rw [Finset.sum_sigma]

end
end Erdos197Density.WindowAffineGeometry

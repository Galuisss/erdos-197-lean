import Erdos197Density.WindowConstantProfiles

/-! Compatibility of limiting residue densities. -/

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

def refinedResidue {q s : ℕ} (r : Fin q) (j : Fin s) : Fin (q * s) :=
  ⟨r + q * j, by
    have hm := Nat.mul_le_mul_left q (show (j : ℕ) + 1 ≤ s from j.isLt)
    nlinarith [r.isLt]⟩

private theorem sum_Ico_blocks (f : ℕ → ℝ) (q a u : ℕ) :
    (∑ j ∈ Finset.Ico (q * a) (q * (a + u)), f j) =
      ∑ k ∈ Finset.Ico a (a + u), ∑ r ∈ Finset.range q, f (q * k + r) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hlo : q * a ≤ q * (a + u) := Nat.mul_le_mul_left q (Nat.le_add_right a u)
    have hhi : q * (a + u) ≤ q * (a + (u + 1)) := Nat.mul_le_mul_left q (by omega)
    rw [← Finset.sum_Ico_consecutive f hlo hhi, ih]
    have hend : q * (a + (u + 1)) = q + q * (a + u) := by ring
    have hshift := Finset.sum_Ico_add f 0 q (q * (a + u))
    simp only [zero_add, Nat.Ico_zero_eq_range] at hshift
    rw [hend, ← hshift]
    rw [show a + (u + 1) = a + u + 1 by omega, Finset.sum_Ico_succ_top (by omega)]

theorem AnchoredWindow.residue_partition_integral_cells {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) {q : ℕ} (hq : 0 < q) (a u : ℕ) :
    (q : ℝ) * (∫ t in Set.Ico ((q : ℝ) * a / w.scale)
      ((q : ℝ) * (a + u : ℕ) / w.scale), w.residueProfile 1 0 t) =
        ∑ r ∈ Finset.range q, ∫ t in Set.Ico ((q : ℝ) * a / w.scale)
          ((q : ℝ) * (a + u : ℕ) / w.scale), w.residueProfile q r t := by
  have hfirst : (∫ t in Set.Ico ((q : ℝ) * a / w.scale)
      ((q : ℝ) * (a + u : ℕ) / w.scale), w.residueProfile 1 0 t) =
      (1 / (w.scale : ℝ)) * ∑ j ∈ Finset.Ico (q * a) (q * (a + u)), w.mark j := by
    have hh := w.residueProfile_integral_cells (q := 1) (by omega) 0 (q * a) (q * u)
    simpa only [Nat.cast_one, one_mul, add_zero, ← Nat.mul_add, Nat.cast_mul] using hh
  rw [hfirst]
  simp_rw [w.residueProfile_integral_cells hq]
  rw [← Finset.mul_sum, Finset.sum_comm, ← sum_Ico_blocks]
  ring

theorem AnchoredWindow.residue_refinement_integral_cells {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) {q s : ℕ} (hq : 0 < q) (hs : 0 < s) (r a u : ℕ) :
    (s : ℝ) * (∫ t in Set.Ico (((q * s : ℕ) : ℝ) * a / w.scale)
      (((q * s : ℕ) : ℝ) * (a + u : ℕ) / w.scale), w.residueProfile q r t) =
        ∑ j ∈ Finset.range s, ∫ t in Set.Ico (((q * s : ℕ) : ℝ) * a / w.scale)
          (((q * s : ℕ) : ℝ) * (a + u : ℕ) / w.scale), w.residueProfile (q * s) (r + q * j) t := by
  have hfirst : (∫ t in Set.Ico (((q * s : ℕ) : ℝ) * a / w.scale)
      (((q * s : ℕ) : ℝ) * (a + u : ℕ) / w.scale), w.residueProfile q r t) =
      ((q : ℝ) / w.scale) *
        ∑ j ∈ Finset.Ico (s * a) (s * (a + u)), w.mark (q * j + r) := by
    have hh := w.residueProfile_integral_cells hq r (s * a) (s * u)
    simpa only [← Nat.mul_add, Nat.cast_mul, mul_assoc] using hh
  rw [hfirst, sum_Ico_blocks]
  simp_rw [w.residueProfile_integral_cells (Nat.mul_pos hq hs)]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hindex : ∀ k j, q * (s * k + j) + r = q * s * k + (r + q * j) := by intro k j; ring
  simp_rw [hindex]
  push_cast
  ring

theorem ConstantResidueProfileLimits.refinement {ratio : ℝ} {w : NearFullWindows ratio}
    {b : ∀ q : ℕ, Fin q → ℝ} {φ : ℕ → ℕ} (h : ConstantResidueProfileLimits w b φ)
    (hφ : StrictMono φ) (hratio : 1 < ratio) (q s : ℕ) (hs : 0 < s) (r : Fin q) :
    (s : ℝ) * b q r = ∑ j : Fin s, b (q * s) (refinedResidue r j) := by
  let p := q * s
  let N := fun n => (w (φ n)).scale
  let a := fun n => ⌊(N n : ℝ) * 1 / p⌋₊
  let B := fun n => ⌊(N n : ℝ) * ratio / p⌋₊
  let left := fun n => (p : ℝ) * a n / N n
  let right := fun n => (p : ℝ) * B n / N n
  let I := fun mode residue n => ∫ t in Set.Ico (left n) (right n),
    (w (φ n)).residueProfile mode residue t
  have hq : 0 < q := r.pos
  have hp : 0 < p := Nat.mul_pos hq hs
  have hleft : Tendsto left atTop (nhds (1 : ℝ)) :=
    w.scaled_floor_tendsto hφ hp (by norm_num)
  have hright : Tendsto right atTop (nhds ratio) :=
    w.scaled_floor_tendsto hφ hp (by linarith)
  have hindex : ∀ n, a n ≤ B n := fun n => Nat.floor_mono (by dsimp [N]; gcongr)
  have horder : ∀ n, left n ≤ right n := by
    intro n
    dsimp [left, right]
    gcongr
    exact hindex n
  have hI : ∀ mode (residue : Fin mode), Tendsto (I mode residue) atTop
      (nhds ((ratio - 1) * b mode residue)) := by
    intro mode residue
    exact w.residueProfile_integral_moving_endpoints φ mode residue hratio.le
      (h.interval mode residue le_rfl le_rfl hratio.le) left right hleft hright horder
  have hcell : ∀ n, (s : ℝ) * I q r n = ∑ j : Fin s, I p (refinedResidue r j) n := by
    intro n
    have hh := (w (φ n)).residue_refinement_integral_cells hq hs r (a n) (B n - a n)
    rw [Nat.add_sub_of_le (hindex n)] at hh
    have hsum : (∑ j : Fin s, I p (refinedResidue r j) n) =
        ∑ j ∈ Finset.range s, I p (r + q * j) n := by
      exact Fin.sum_univ_eq_sum_range (fun j => I p (r + q * j) n) s
    rw [hsum]
    exact hh
  have hsumlim := tendsto_finsetSum Finset.univ (fun (j : Fin s) _ => hI p (refinedResidue r j))
  have hleftlim := (hI q r).const_mul (s : ℝ)
  have hsumlim' : Tendsto (fun n => ∑ j : Fin s, I p (refinedResidue r j) n) atTop
      (nhds ((s : ℝ) * ((ratio - 1) * b q r))) := by simpa only [hcell] using hleftlim
  have heq := tendsto_nhds_unique hsumlim' hsumlim
  apply mul_left_cancel₀ (show ratio - 1 ≠ 0 from by linarith)
  calc
    (ratio - 1) * ((s : ℝ) * b q r) = (s : ℝ) * ((ratio - 1) * b q r) := by ring
    _ = ∑ j : Fin s, (ratio - 1) * b p (refinedResidue r j) := heq
    _ = (ratio - 1) * ∑ j : Fin s, b p (refinedResidue r j) := (Finset.mul_sum _ _ _).symm

theorem ConstantResidueProfileLimits.sum_eq_half {ratio : ℝ} {w : NearFullWindows ratio}
    {b : ∀ q : ℕ, Fin q → ℝ} {φ : ℕ → ℕ} (h : ConstantResidueProfileLimits w b φ)
    (hφ : StrictMono φ) (hratio : 1 < ratio) (hhalf : b 1 0 = 1 / 2) (q : ℕ) :
    (∑ r : Fin q, b q r) = (q : ℝ) / 2 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have hh := h.refinement hφ hratio 1 q hq (0 : Fin 1)
    have hchild : ∀ j : Fin q, b (1 * q) (refinedResidue (0 : Fin 1) j) = b q j := by
      intro j
      congr 1 <;> simp [refinedResidue, Fin.heq_ext_iff (Nat.one_mul q)]
    simp_rw [hchild, hhalf] at hh
    simpa only [div_eq_mul_inv, one_div, one_mul] using hh.symm

theorem ConstantResidueProfileLimits.doubling {ratio : ℝ} {w : NearFullWindows ratio}
    {b : ∀ q : ℕ, Fin q → ℝ} {φ : ℕ → ℕ} (h : ConstantResidueProfileLimits w b φ)
    (hφ : StrictMono φ) (hratio : 1 < ratio) (q : ℕ) (r : Fin q) :
    (2 : ℝ) * b q r = b (q * 2) (refinedResidue r (0 : Fin 2)) +
      b (q * 2) (refinedResidue r (1 : Fin 2)) := by
  have hh := h.refinement hφ hratio q 2 (by omega) r
  simpa only [Nat.cast_ofNat, Fin.sum_univ_two] using hh

end Erdos197Density

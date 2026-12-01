import Erdos197Density.CertificateCheck.CellIntegral

namespace Erdos197Density.Certificates

open MeasureTheory

private theorem partitionCheck_cell_bounds {cells : List CertificateCell} {left : ℚ}
    (h : partitionCheck left cells = true) :
    ∀ cell ∈ cells, cell.lower < cell.upper ∧ cell.upper ≤ 1 := by
  induction cells generalizing left with
  | nil => simp
  | cons head tail ih =>
    have hparts := h
    simp only [partitionCheck, Bool.and_eq_true, decide_eq_true_eq] at hparts
    obtain ⟨hhead', htail⟩ := hparts
    intro cell hcell
    rcases List.mem_cons.mp hcell with rfl | hcell
    · exact hhead'.2
    · exact ih htail cell hcell

/-- The checked adjacent cells partition the interval of integration exactly. -/
theorem partitionCheck_integral_sum (F : ℝ → ℝ)
    (hint : ∀ a b, IntervalIntegrable F volume a b) (cells : List CertificateCell) (left : ℚ)
    (hcheck : partitionCheck left cells = true) :
    (cells.map (fun cell => ∫ s in (cell.lower : ℝ)..(cell.upper : ℝ), F s)).sum =
      ∫ s in (left : ℝ)..1, F s := by
  induction cells generalizing left with
  | nil =>
    have hleft : left = 1 := of_decide_eq_true hcheck
    simp only [hleft, Rat.cast_one, List.map_nil, List.sum_nil, intervalIntegral.integral_same]
  | cons cell rest ih =>
    have hparts := hcheck
    simp only [partitionCheck, Bool.and_eq_true, decide_eq_true_eq] at hparts
    obtain ⟨hcell', hrest⟩ := hparts
    rw [List.map_cons, List.sum_cons, ih cell.upper hrest, hcell'.1]
    exact intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)

/-- Kernel-checked cell arithmetic and genuine profile line bounds imply the certified integral bound. -/
theorem certificate_profileMass_le_bound {certificate : Certificate} {f : ℝ → ℝ}
    (harithmetic : ArithmeticValid certificate) (hf : CertificateProfileBounds certificate f) :
    profileMass f ≤ (certificate.bound : ℝ) := by
  let F : ℝ → ℝ := fun s => ∑ level ∈ Finset.range certificate.levels, dyadicValue f s level
  have hF : ∀ a b, IntervalIntegrable F volume a b :=
    fun a b => dyadicPrefix_intervalIntegrable hf.measurable (fun t => ⟨hf.nonneg t, hf.le_one t⟩)
      certificate.levels a b
  have hcell : ∀ cell ∈ certificate.cells,
      2 * (∫ s in (cell.lower : ℝ)..(cell.upper : ℝ), F s) ≤ (cellIntegral cell : ℝ) := by
    intro cell hmem
    exact hf.cell_integral_bound (harithmetic.covers cell hmem)
      (partitionCheck_cell_bounds harithmetic.partition cell hmem).1.le
  have hpartition := partitionCheck_integral_sum F hF certificate.cells (1 / 2) harithmetic.partition
  have hcast : (certificate.cells.map (fun cell => (cellIntegral cell : ℝ))).sum =
      ((certificate.cells.map cellIntegral).sum : ℚ) := by
    induction certificate.cells with
    | nil => simp
    | cons head tail ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih]
  have hintegrated : 2 * (∫ s in (1 / 2 : ℝ)..1, F s) ≤ (certificate.integrated : ℝ) := by
    calc
      _ = (certificate.cells.map (fun cell =>
          2 * (∫ s in (cell.lower : ℝ)..(cell.upper : ℝ), F s))).sum := by
        rw [List.sum_map_mul_left, hpartition]
        norm_num
      _ ≤ (certificate.cells.map (fun cell => (cellIntegral cell : ℝ))).sum := List.sum_le_sum hcell
      _ = (certificate.integrated : ℝ) := by rw [hcast, harithmetic.integral_sum]
  have htail : (certificate.tail : ℝ) = 2 / (2 : ℝ) ^ certificate.levels := by
    rw [harithmetic.tail_value]
    push_cast
    exact (dyadic_tail_eq certificate.levels harithmetic.parameters.2.2).symm
  calc
    profileMass f ≤ 2 * (∫ s in (1 / 2 : ℝ)..1, F s) + 2 / (2 : ℝ) ^ certificate.levels :=
      profileMass_le_dyadic_integral_tail hf.measurable (fun t => ⟨hf.nonneg t, hf.le_one t⟩) _
    _ ≤ (certificate.integrated : ℝ) + (certificate.tail : ℝ) := by rw [htail]; linarith only [hintegrated]
    _ = (certificate.bound : ℝ) := by exact_mod_cast harithmetic.bound_value.symm

end Erdos197Density.Certificates

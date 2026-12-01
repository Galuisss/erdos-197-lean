import Erdos197Density.CertificateCheck.Soundness
import Erdos197Density.CertificateCheck.Chunks

/-! Direct affine-cover certificates for the single-difference integral. -/

namespace Erdos197Density.Certificates

open MeasureTheory

def SingleLineArithmetic (line : AffineBound) : Prop :=
  line.source.isJoint = false ∧
    0 ≤ line.constant + line.slope * line.lower ∧
      0 ≤ line.constant + line.slope * line.upper

instance (line : AffineBound) : Decidable (SingleLineArithmetic line) := by
  unfold SingleLineArithmetic
  infer_instance

structure SingleArithmeticValid (certificate : Certificate) : Prop where
  levels : certificate.levels = 1
  partition : partitionCheck 0 certificate.cells = true
  lines : ∀ line ∈ certificate.lines.toList, SingleLineArithmetic line
  covers : ∀ cell ∈ certificate.cells, CellCoverValid certificate cell
  integral_sum : (certificate.cells.map cellIntegral).sum = certificate.integrated
  tail : certificate.tail = 0
  bound : certificate.bound = certificate.integrated

def checkSingleLineChunk (lines : List AffineBound) : Bool :=
  lines.all (fun line => decide (SingleLineArithmetic line))

theorem checkSingleLineChunk_sound {lines : List AffineBound}
    (h : checkSingleLineChunk lines = true) :
    ∀ line ∈ lines, SingleLineArithmetic line := by
  simpa only [checkSingleLineChunk, List.all_eq_true, decide_eq_true_eq] using h

theorem singleArithmeticValid_of_chunks {certificate : Certificate}
    {lineChunks : List (List AffineBound)} {cellChunks : List (List CertificateCell)}
    {integrals : List ℚ}
    (hlines : certificate.lines = lineChunks.flatten.toArray)
    (hcells : certificate.cells = cellChunks.flatten)
    (hlineChecks : ∀ lines ∈ lineChunks, checkSingleLineChunk lines = true)
    (hcellChecks : List.Forall₂
      (fun cells integral => checkCellChunk certificate cells integral = true) cellChunks integrals)
    (hlevels : certificate.levels = 1)
    (hpartition : partitionCheck 0 certificate.cells = true)
    (hintegral : integrals.sum = certificate.integrated)
    (htail : certificate.tail = 0)
    (hbound : certificate.bound = certificate.integrated) :
    SingleArithmeticValid certificate := by
  refine ⟨hlevels, hpartition, ?_, ?_, ?_, htail, hbound⟩
  · intro line hline
    rw [hlines] at hline
    simp only [List.mem_flatten] at hline
    obtain ⟨lines, hlines, hline⟩ := hline
    exact checkSingleLineChunk_sound (hlineChecks lines hlines) line hline
  · rw [hcells]
    exact cellChunks_covers hcellChecks
  · rw [hcells, cellChunks_integral hcellChecks, hintegral]

theorem singleLineArithmetic_nonneg {line : AffineBound} (h : SingleLineArithmetic line)
    {t : ℝ} (ht : t ∈ Set.Icc (line.lower : ℝ) (line.upper : ℝ)) :
    0 ≤ line.value t := by
  have hlo : (0 : ℝ) ≤ (line.constant : ℝ) + (line.slope : ℝ) * (line.lower : ℝ) := by
    exact_mod_cast h.2.1
  have hhi : (0 : ℝ) ≤ (line.constant : ℝ) + (line.slope : ℝ) * (line.upper : ℝ) := by
    exact_mod_cast h.2.2
  unfold AffineBound.value
  by_cases hs : 0 ≤ (line.slope : ℝ)
  · have := mul_le_mul_of_nonneg_left ht.1 hs
    linarith
  · have := mul_le_mul_of_nonpos_left ht.2 (le_of_not_ge hs)
    linarith

theorem partitionCheck_cell_order {cells : List CertificateCell} {left : ℚ}
    (h : partitionCheck left cells = true) :
    ∀ cell ∈ cells, cell.lower < cell.upper := by
  induction cells generalizing left with
  | nil => simp
  | cons cell rest ih =>
    simp only [partitionCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    intro other ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact h.1.2.1
    · exact ih h.2 _ ho

theorem single_certificate_profileMass_le_bound {certificate : Certificate} {f : ℝ → ℝ}
    (hc : SingleArithmeticValid certificate) (hf : CertificateProfileBounds certificate f) :
    profileMass f ≤ (certificate.bound : ℝ) := by
  have hint : ∀ a b, IntervalIntegrable f volume a b :=
    bounded_profile_intervalIntegrable hf.measurable (fun t => ⟨hf.nonneg t, hf.le_one t⟩)
  have hcell : ∀ cell ∈ certificate.cells,
      2 * (∫ t in (cell.lower : ℝ)..(cell.upper : ℝ), f t) ≤ (cellIntegral cell : ℝ) := by
    intro cell hm
    simpa [hc.levels, dyadicValue] using
      hf.cell_integral_bound (hc.covers cell hm) (partitionCheck_cell_order hc.partition cell hm).le
  have hpartition := partitionCheck_integral_sum f hint certificate.cells 0 hc.partition
  have hcast : (certificate.cells.map (fun cell => (cellIntegral cell : ℝ))).sum =
      ((certificate.cells.map cellIntegral).sum : ℚ) := by
    induction certificate.cells with
    | nil => simp
    | cons head tail ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih]
  calc
    profileMass f = 2 * (∫ t in (0 : ℝ)..1, f t) := by
      rw [profileMass, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    _ = (certificate.cells.map (fun cell =>
        2 * (∫ t in (cell.lower : ℝ)..(cell.upper : ℝ), f t))).sum := by
      rw [List.sum_map_mul_left, hpartition]
      norm_num
    _ ≤ (certificate.cells.map (fun cell => (cellIntegral cell : ℝ))).sum := List.sum_le_sum hcell
    _ = (certificate.bound : ℝ) := by rw [hcast, hc.integral_sum, hc.bound]

end Erdos197Density.Certificates

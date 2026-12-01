import Erdos197Density.CertificateCheck

/-! Compositional checking of certificate arithmetic in bounded-size chunks. -/

namespace Erdos197Density.Certificates

def checkLineChunk (lines : List AffineBound) : Bool :=
  lines.all (fun line => decide (SourceDomainValid line))

def checkCellChunk (certificate : Certificate) (cells : List CertificateCell) (integral : ℚ) : Bool :=
  cells.all (fun cell => decide (CellCoverValid certificate cell)) &&
    decide ((cells.map cellIntegral).sum = integral)

theorem lineChunk_sound {lines : List AffineBound} (h : checkLineChunk lines = true) :
    ∀ line ∈ lines, SourceDomainValid line := by
  simpa only [checkLineChunk, List.all_eq_true, decide_eq_true_eq] using h

theorem cellChunk_sound {certificate : Certificate} {cells : List CertificateCell} {integral : ℚ}
    (h : checkCellChunk certificate cells integral = true) :
    (∀ cell ∈ cells, CellCoverValid certificate cell) ∧
      (cells.map cellIntegral).sum = integral := by
  simpa only [checkCellChunk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using h

theorem cellChunks_covers {certificate : Certificate} {chunks : List (List CertificateCell)}
    {integrals : List ℚ}
    (h : List.Forall₂ (fun cells integral => checkCellChunk certificate cells integral = true)
      chunks integrals) :
    ∀ cell ∈ chunks.flatten, CellCoverValid certificate cell := by
  induction h with
  | nil => simp
  | @cons cells integral chunks integrals hhead htail ih =>
    intro cell hcell
    simp only [List.flatten_cons, List.mem_append] at hcell
    rcases hcell with hcell | hcell
    · exact (cellChunk_sound hhead).1 cell hcell
    · exact ih cell hcell

theorem cellChunks_integral {certificate : Certificate} {chunks : List (List CertificateCell)}
    {integrals : List ℚ}
    (h : List.Forall₂ (fun cells integral => checkCellChunk certificate cells integral = true)
      chunks integrals) :
    (chunks.flatten.map cellIntegral).sum = integrals.sum := by
  induction h with
  | nil => rfl
  | cons hhead htail ih =>
    simp only [List.flatten_cons, List.map_append, List.sum_append, List.sum_cons]
    rw [(cellChunk_sound hhead).2, ih]

theorem arithmeticValid_of_chunks {certificate : Certificate}
    {lineChunks : List (List AffineBound)} {cellChunks : List (List CertificateCell)}
    {integrals : List ℚ}
    (hlines : certificate.lines = lineChunks.flatten.toArray)
    (hcells : certificate.cells = cellChunks.flatten)
    (hlineChecks : ∀ lines ∈ lineChunks, checkLineChunk lines = true)
    (hcellChecks : List.Forall₂
      (fun cells integral => checkCellChunk certificate cells integral = true) cellChunks integrals)
    (hparameters : ParametersValid certificate)
    (hpartition : partitionCheck (1 / 2) certificate.cells = true)
    (hintegral : integrals.sum = certificate.integrated)
    (htail : certificate.tail = 1 / (2 : ℚ) ^ (certificate.levels - 1))
    (hbound : certificate.bound = certificate.integrated + certificate.tail) :
    ArithmeticValid certificate := by
  refine ⟨hparameters, hpartition, ?_, ?_, ?_, htail, hbound⟩
  · intro line hline
    rw [hlines] at hline
    simp only [List.mem_flatten] at hline
    obtain ⟨lines, hlines, hline⟩ := hline
    exact lineChunk_sound (hlineChecks lines hlines) line hline
  · rw [hcells]
    exact cellChunks_covers hcellChecks
  · rw [hcells, cellChunks_integral hcellChecks, hintegral]

end Erdos197Density.Certificates

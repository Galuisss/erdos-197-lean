import Erdos197Density.CertificateData

/-! Exact arithmetic checks for dyadic path-cover certificates. -/

namespace Erdos197Density.Certificates

def Source.isJoint : Source → Bool
  | .jointTrivial _ | .jointRow _ _ _ => true
  | _ => false

def TermDomainValid (certificate : Certificate) (cell : CertificateCell) (term : CoverTerm) : Prop :=
  match certificate.lines[term.lineIndex]? with
  | none => False
  | some line =>
      term.level < certificate.levels ∧
      (term.joint = true → 0 < term.level) ∧
      line.source.isJoint = term.joint ∧
      line.lower ≤ cell.lower / (2 : ℚ) ^ term.level ∧
      cell.upper / (2 : ℚ) ^ term.level ≤ line.upper

instance (certificate : Certificate) (cell : CertificateCell) (term : CoverTerm) :
    Decidable (TermDomainValid certificate cell term) := by
  unfold TermDomainValid
  split <;> infer_instance

def termConstant (certificate : Certificate) (term : CoverTerm) : ℚ :=
  ((certificate.lines[term.lineIndex]?).map (fun line =>
    line.constant / (2 : ℚ) ^ (term.level + if term.joint then 1 else 0))).getD 0

def termSlope (certificate : Certificate) (term : CoverTerm) : ℚ :=
  ((certificate.lines[term.lineIndex]?).map (fun line =>
    line.slope / (2 : ℚ) ^ (2 * term.level + if term.joint then 1 else 0))).getD 0

def covers (term : CoverTerm) (level : ℕ) : Bool :=
  decide (level = term.level) || (term.joint && decide (level + 1 = term.level))

def CellCoverValid (certificate : Certificate) (cell : CertificateCell) : Prop :=
  (∀ term ∈ cell.cover, TermDomainValid certificate cell term) ∧
  (∀ level : Fin certificate.levels, cell.cover.any (fun term => covers term level.val) = true) ∧
  ((cell.cover.filter (fun term => term.joint)).map CoverTerm.level).Nodup ∧
  ((cell.cover.filter (fun term => !term.joint)).map CoverTerm.level).Nodup ∧
  (cell.cover.map (termConstant certificate)).sum = cell.constant ∧
  (cell.cover.map (termSlope certificate)).sum = cell.slope

set_option synthInstance.maxSize 512 in
instance (certificate : Certificate) (cell : CertificateCell) :
    Decidable (CellCoverValid certificate cell) := by
  unfold CellCoverValid
  infer_instance

def cellIntegral (cell : CertificateCell) : ℚ :=
  2 * cell.constant * (cell.upper - cell.lower) +
    cell.slope * (cell.upper ^ 2 - cell.lower ^ 2)

/-- Cells meet exactly and run from the specified left endpoint to one. -/
def partitionCheck (left : ℚ) : List CertificateCell → Bool
  | [] => decide (left = 1)
  | cell :: rest =>
      decide (cell.lower = left ∧ cell.lower < cell.upper ∧ cell.upper ≤ 1) &&
        partitionCheck cell.upper rest

def ParametersValid (certificate : Certificate) : Prop :=
  0 ≤ certificate.budget ∧ certificate.budget ≤ 1 ∧ 0 < certificate.levels

instance (certificate : Certificate) : Decidable (ParametersValid certificate) := by
  unfold ParametersValid
  infer_instance

def SourceDomainValid (line : AffineBound) : Prop :=
  match line.source with
  | .singleTrivial =>
      line.constant = 1 ∧ line.slope = -1 ∧ line.lower = 0 ∧ line.upper = 1
  | .jointTrivial upperHalf =>
      if upperHalf then
        line.constant = 2 ∧ line.slope = -2 ∧ line.lower = 1 / 2 ∧ line.upper = 1
      else line.constant = 6 ∧ line.slope = -10 ∧ line.lower = 0 ∧ line.upper = 1 / 2
  | .singleRow q n price =>
      0 < q ∧ 960 % q = 0 ∧ q ≤ n ∧ n < 384 ∧ price ≤ 256 ∧
      line.lower = (q : ℚ) / (n + 1) ∧ line.upper = (q : ℚ) / n
  | .jointRow q n price =>
      0 < q ∧ 960 % q = 0 ∧ q ≤ n ∧ n < 192 ∧ price ≤ 256 ∧
      line.lower = (q : ℚ) / (n + 1) ∧ line.upper = (q : ℚ) / n
  | .singleTail q minimum charge _rate _remainder =>
      0 < q ∧ 960 % q = 0 ∧ q ≤ minimum ∧ minimum ≤ 384 ∧ 0 ≤ charge ∧
      line.lower = 0 ∧ line.upper = (q : ℚ) / 384

set_option synthInstance.maxSize 512 in
instance (line : AffineBound) : Decidable (SourceDomainValid line) := by
  unfold SourceDomainValid
  split
  · infer_instance
  · split <;> infer_instance
  · infer_instance
  · infer_instance
  · infer_instance

structure ArithmeticValid (certificate : Certificate) : Prop where
  parameters : ParametersValid certificate
  partition : partitionCheck (1 / 2) certificate.cells = true
  source_domains : ∀ line ∈ certificate.lines.toList, SourceDomainValid line
  covers : ∀ cell ∈ certificate.cells, CellCoverValid certificate cell
  integral_sum : (certificate.cells.map cellIntegral).sum = certificate.integrated
  tail_value : certificate.tail = 1 / (2 : ℚ) ^ (certificate.levels - 1)
  bound_value : certificate.bound = certificate.integrated + certificate.tail

def checkArithmetic (certificate : Certificate) : Bool :=
  decide (ParametersValid certificate) &&
    partitionCheck (1 / 2) certificate.cells &&
    certificate.lines.toList.all (fun line => decide (SourceDomainValid line)) &&
    certificate.cells.all (fun cell => decide (CellCoverValid certificate cell)) &&
    decide ((certificate.cells.map cellIntegral).sum = certificate.integrated) &&
    decide (certificate.tail = 1 / (2 : ℚ) ^ (certificate.levels - 1)) &&
    decide (certificate.bound = certificate.integrated + certificate.tail)

theorem checkArithmetic_sound {certificate : Certificate} (h : checkArithmetic certificate = true) :
    ArithmeticValid certificate := by
  simp only [checkArithmetic, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2,
    h.1.1.2, h.1.2, h.2⟩

theorem checkArithmetic_complete {certificate : Certificate} (h : ArithmeticValid certificate) :
    checkArithmetic certificate = true := by
  simp only [checkArithmetic, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨⟨h.parameters, h.partition⟩, h.source_domains⟩, h.covers⟩,
    h.integral_sum⟩, h.tail_value⟩, h.bound_value⟩

theorem covered_level_of_valid {certificate : Certificate} {cell : CertificateCell}
    (h : CellCoverValid certificate cell) (level : Fin certificate.levels) :
    ∃ term ∈ cell.cover,
      level.val = term.level ∨ (term.joint = true ∧ level.val + 1 = term.level) := by
  obtain ⟨term, hterm, hc⟩ := List.any_eq_true.mp (h.2.1 level)
  refine ⟨term, hterm, ?_⟩
  simpa only [covers, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hc

end Erdos197Density.Certificates

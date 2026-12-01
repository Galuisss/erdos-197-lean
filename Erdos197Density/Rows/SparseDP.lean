import Erdos197Density.Rows.DPCheck
import Erdos197Density.Rows.Unrestricted

/-! Sparse checked DP entries, with unrestricted bounds at all other keys. -/

namespace Erdos197Density.Rows

structure RowBoundEntry where
  kind : ScoreKind
  gap : ℕ
  length : ℕ
  holes : ℕ
  upper : ℕ
  rule : RowBoundRule

structure SparseRowBounds where
  size : ℕ
  entry : ℕ → RowBoundEntry
  find : ScoreKind → ℕ → ℕ → ℕ → ℕ

def SparseRowBounds.Found (data : SparseRowBounds) (kind : ScoreKind) (gap length holes : ℕ) : Prop :=
  let i := data.find kind gap length holes
  i < data.size ∧ (data.entry i).kind = kind ∧ (data.entry i).gap = gap ∧
    (data.entry i).length = length ∧ (data.entry i).holes = holes

instance (data : SparseRowBounds) (kind : ScoreKind) (gap length holes : ℕ) :
    Decidable (data.Found kind gap length holes) := by
  unfold SparseRowBounds.Found
  infer_instance

def SparseRowBounds.table (data : SparseRowBounds) : RowBoundTable :=
  fun kind gap length holes => if data.Found kind gap length holes then
    (data.entry (data.find kind gap length holes)).upper else unrestrictedBound kind gap length

def SparseRowBounds.rule (data : SparseRowBounds) (kind : ScoreKind) (gap length holes : ℕ) : RowBoundRule :=
  if data.Found kind gap length holes then (data.entry (data.find kind gap length holes)).rule else .trivial

def checkSparseEntry (data : SparseRowBounds) (inputs : ℕ → BoundEntry) (index : ℕ) : Bool :=
  let e := data.entry index
  checkRowRule data.table inputs unrestrictedBound e.kind e.gap e.length e.holes e.rule

theorem sparseDP_valid (data : SparseRowBounds) (inputs : ℕ → BoundEntry)
    (hinputs : ∀ i, BoundForRows (inputs i).kind (inputs i).gap (inputs i).length
      (inputs i).holes (inputs i).upper)
    (hcheck : ∀ i, i < data.size → checkSparseEntry data inputs i = true)
    (kind : ScoreKind) (maxGap maxLength cap : ℕ) :
    ∀ q, 0 < q → q ≤ maxGap → ∀ n, n ≤ maxLength → ∀ h, h ≤ cap →
      BoundForRows kind q n h (data.table kind q n h) := by
  apply rowDP_valid (data.rule kind) hinputs unrestricted_boundForRows
  intro q _ _ n _ h _ _
  by_cases hf : data.Found kind q n h
  · have hfound := hf
    obtain ⟨hi, hk, hq, hn, hh⟩ := hf
    have hc := hcheck (data.find kind q n h) hi
    simp only [checkSparseEntry] at hc
    rw [hk, hq, hn, hh] at hc
    simpa only [SparseRowBounds.rule, if_pos hfound] using hc
  · simp only [SparseRowBounds.rule, if_neg hf, checkRowRule, SparseRowBounds.table,
      if_neg hf, le_refl, decide_true]

end Erdos197Density.Rows

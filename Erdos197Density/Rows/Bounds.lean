import Erdos197Density.Rows.HoleSplit
import Erdos197Density.Rows.WordScores

/-! Semantic row bounds and the first-hole recurrence. -/

namespace Erdos197Density.Rows

def RealizableRow (length : ℕ) (w : ℕ → Option Bool) : Prop :=
  ∃ rank cut, Admissible (present (fun i : Fin length => w i.val)) rank ∧
    IsPrefix (fun i : Fin length => w i.val) rank cut

theorem RealizableRow.affine {length : ℕ} {w : ℕ → Option Bool}
    (hw : RealizableRow length w) (start step size : ℕ) (hstep : 0 < step)
    (hindices : ∀ i, i < size → start + step * i < length) :
    RealizableRow size (fun i => w (start + step * i)) := by
  obtain ⟨rank, cut, ha, hp⟩ := hw
  refine ⟨fun i => rank (start + step * i), cut, ?_, ?_⟩
  · apply (ha.affine start step hstep).mono
    intro i hi
    obtain ⟨hi, hsome⟩ := hi
    exact ⟨hindices i hi, hsome⟩
  · intro i b hb
    exact hp ⟨start + step * i.val, hindices i.val i.isLt⟩ b hb

theorem RealizableRow.take {length : ℕ} {w : ℕ → Option Bool}
    (hw : RealizableRow length w) (size : ℕ) (hsize : size ≤ length) :
    RealizableRow size w := by
  simpa only [zero_add, one_mul] using hw.affine 0 1 size (by omega)
    (fun i hi => by omega)

theorem RealizableRow.drop {length : ℕ} {w : ℕ → Option Bool}
    (hw : RealizableRow length w) (start size : ℕ) (hsize : start + size ≤ length) :
    RealizableRow size (fun i => w (start + i)) := by
  simpa only [one_mul] using hw.affine start 1 size (by omega) (fun i hi => by omega)

theorem realizableRow_of_prefix {length : ℕ} {w : Row length} {rank : ℕ → ℕ} {cut : ℕ}
    (ha : Admissible (present w) rank) (hp : IsPrefix w rank cut) :
    RealizableRow length (extend w) := by
  have he : (fun i : Fin length => extend w i.val) = w := funext (fun i => extend_apply w i)
  refine ⟨rank, cut, ?_, ?_⟩ <;> rw [he]
  · exact ha
  · exact hp

def indexIntegerScore (kind : ScoreKind) (w : ℕ → Option Bool) (length gap : ℕ) : ℕ :=
  match kind with
  | .single => indexScore w length gap
  | .joint => indexJointScore w length gap

theorem integerScore_eq_indexIntegerScore {length : ℕ} (w : Row length) (gap : ℕ) (kind : ScoreKind) :
    integerScore kind w gap = indexIntegerScore kind (extend w) length gap := by
  cases kind
  · exact score_eq_indexScore w gap
  · exact jointScore_eq_indexJointScore w gap

def BoundForRows (kind : ScoreKind) (gap length holes upper : ℕ) : Prop :=
  ∀ w, RealizableRow length w → indexHoleCount w length = holes →
    indexIntegerScore kind w length gap ≤ upper

def holeCrossCost (kind : ScoreKind) (length position gap : ℕ) : ℕ :=
  match kind with
  | .single => 2 * ((length - gap) - (position - gap) - (length - position - 1 - gap))
  | .joint => 4 * ((length - gap) - (position - gap) - (length - position - 1 - gap)) +
      8 * ((length - 2 * gap) - (position - 2 * gap) - (length - position - 1 - 2 * gap))

def holePenalty (kind : ScoreKind) (length position gap : ℕ) : ℕ :=
  match kind with
  | .single => (if gap ≤ position then 1 else 0) + (if gap ≤ length - position - 1 then 1 else 0)
  | .joint => 2 * ((if gap ≤ position then 1 else 0) + (if gap ≤ length - position - 1 then 1 else 0)) +
      4 * ((if 2 * gap ≤ position then 1 else 0) + (if 2 * gap ≤ length - position - 1 then 1 else 0))

def firstHoleBound (kind : ScoreKind) (gap : ℕ) (full : ℕ → ℕ) (upper : ℕ → ℕ → ℕ)
    (length holes : ℕ) : ℕ :=
  (Finset.range (length - holes + 1)).sup (fun position =>
    full position + upper (length - position - 1) (holes - 1) +
      holeCrossCost kind length position gap - holePenalty kind length position gap)

theorem firstHoleBound_valid {kind : ScoreKind} {gap length holes : ℕ}
    {full : ℕ → ℕ} {upper : ℕ → ℕ → ℕ} (hgap : 0 < gap) (hholes : 0 < holes)
    (hfull : ∀ size, size < length → BoundForRows kind gap size 0 (full size))
    (hupper : ∀ size, size < length → ∀ h, BoundForRows kind gap size h (upper size h)) :
    BoundForRows kind gap length holes (firstHoleBound kind gap full upper length holes) := by
  intro w hw hcount
  obtain ⟨position, hposition, hhole, hfirst, hbudget⟩ := exists_first_hole w length (by omega)
  have hleftReal := hw.take position hposition.le
  have hrightReal := hw.drop (position + 1) (length - position - 1) (by omega)
  have hleftCount : indexHoleCount w position = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [hfirst i (Finset.mem_range.mp hi)]
  have hrightCount :
      indexHoleCount (fun i => w (position + 1 + i)) (length - position - 1) = holes - 1 := by
    have he := indexHoleCount_first_hole w length position hposition hhole hfirst
    omega
  have hleftBound := hfull position hposition w hleftReal hleftCount
  have hrightBound := hupper (length - position - 1) (by omega) (holes - 1)
    (fun i => w (position + 1 + i)) hrightReal hrightCount
  have hsplit : indexIntegerScore kind w length gap + holePenalty kind length position gap ≤
      indexIntegerScore kind w position gap +
        indexIntegerScore kind (fun i => w (position + 1 + i)) (length - position - 1) gap +
        holeCrossCost kind length position gap := by
    cases kind
    · exact indexScore_hole_split w length position gap hposition hgap hhole
    · simpa only [indexIntegerScore, holePenalty, holeCrossCost, Nat.add_assoc] using
        indexJointScore_hole_split w length position gap hposition hgap hhole
  have hbound : indexIntegerScore kind w length gap ≤
      full position + upper (length - position - 1) (holes - 1) +
        holeCrossCost kind length position gap - holePenalty kind length position gap := by
    omega
  apply hbound.trans
  exact Finset.le_sup (f := fun position =>
    full position + upper (length - position - 1) (holes - 1) +
      holeCrossCost kind length position gap - holePenalty kind length position gap)
    (Finset.mem_range.mpr (by omega))

theorem indexScore_congr {w v : ℕ → Option Bool} {length gap : ℕ}
    (h : ∀ i, i < length → w i = v i) : indexScore w length gap = indexScore v length gap := by
  unfold indexScore
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [h i (by omega), h (i + gap) (by omega)]

theorem indexIntegerScore_congr (kind : ScoreKind) {w v : ℕ → Option Bool} {length gap : ℕ}
    (h : ∀ i, i < length → w i = v i) :
    indexIntegerScore kind w length gap = indexIntegerScore kind v length gap := by
  cases kind
  · exact indexScore_congr h
  · simp only [indexIntegerScore, indexJointScore]
    rw [indexScore_congr h, indexScore_congr h]

theorem indexHoleCount_zero_iff (w : ℕ → Option Bool) (length : ℕ) :
    indexHoleCount w length = 0 ↔ ∀ i, i < length → w i ≠ none := by
  constructor
  · intro hzero i hi hnone
    have hle : (if w i = none then (1 : ℕ) else 0) ≤ indexHoleCount w length :=
      Finset.single_le_sum (f := fun i => if w i = none then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    simp only [hnone, ↓reduceIte, hzero] at hle
    omega
  · intro hnone
    apply Finset.sum_eq_zero
    intro i hi
    simp [hnone i (Finset.mem_range.mp hi)]

theorem RealizableRow.no_holes_word {length : ℕ} {w : ℕ → Option Bool}
    (hw : RealizableRow length w) (hzero : indexHoleCount w length = 0) :
    RealizableWord length (encodeWord (fun i : Fin length => (w i.val).getD false)) := by
  obtain ⟨rank, cut, ha, hp⟩ := hw
  have hnone := (indexHoleCount_zero_iff w length).mp hzero
  have hfull : Set.Iio length ⊆ present (fun i : Fin length => w i.val) := by
    intro i hi
    refine ⟨hi, ?_⟩
    cases hwi : w i with
    | none => exact False.elim (hnone i hi hwi)
    | some b => simp [hwi]
  apply encodeWord_realizable (ha.mono hfull) cut
  intro i
  cases hwi : w i.val with
  | none => exact False.elim (hnone i.val i.isLt hwi)
  | some b => simpa only [hwi, Option.getD_some] using hp i b hwi

theorem indexIntegerScore_of_no_holes (kind : ScoreKind) (w : ℕ → Option Bool) (length gap : ℕ)
    (hzero : indexHoleCount w length = 0) :
    indexIntegerScore kind w length gap =
      integerWordScore kind length gap (encodeWord (fun i : Fin length => (w i.val).getD false)) := by
  let marks := fun i : Fin length => (w i.val).getD false
  let row : Row length := fun i => some (marks i)
  have hnone := (indexHoleCount_zero_iff w length).mp hzero
  have hext : ∀ i, i < length → extend row i = w i := by
    intro i hi
    rw [show extend row i = row ⟨i, hi⟩ by simp [extend, hi]]
    cases hwi : w i with
    | none => exact False.elim (hnone i hi hwi)
    | some b => simp [row, marks, hwi]
  calc
    _ = indexIntegerScore kind (extend row) length gap :=
      indexIntegerScore_congr kind (fun i hi => (hext i hi).symm)
    _ = integerScore kind row gap := (integerScore_eq_indexIntegerScore row gap kind).symm
    _ = _ := integerScore_encodeWord marks gap kind

theorem boundForRows_of_complete_table {kind : ScoreKind} {length gap upper : ℕ} {table : WordTable}
    (hcheck : checkTableBound kind length gap upper table = true) (hcomplete : TableComplete length table) :
    BoundForRows kind gap length 0 upper := by
  intro w hw hzero
  rw [indexIntegerScore_of_no_holes kind w length gap hzero]
  exact checkTableBound_sound hcheck hcomplete (hw.no_holes_word hzero)

theorem indexHoleCount_congr {w v : ℕ → Option Bool} {length : ℕ}
    (h : ∀ i, i < length → w i = v i) : indexHoleCount w length = indexHoleCount v length := by
  unfold indexHoleCount
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem BoundEntry.boundForRows {entry : BoundEntry} (hvalid : entry.Valid) :
    BoundForRows entry.kind entry.gap entry.length entry.holes entry.upper := by
  intro w hw hcount
  obtain ⟨rank, cut, ha, hp⟩ := hw
  let row : Row entry.length := fun i => w i.val
  have hext : ∀ i, i < entry.length → extend row i = w i := by
    intro i hi
    simp [extend, hi, row]
  have hrowCount : holeCount row = entry.holes := by
    rw [holeCount_eq_indexHoleCount, indexHoleCount_congr hext, hcount]
  have hscreen := fastScreen_of_fourAPScreen (fourAPScreen_of_prefix ha hp)
  have hbound := hvalid row hrowCount hscreen
  rw [integerScore_eq_indexIntegerScore, indexIntegerScore_congr entry.kind hext] at hbound
  exact hbound

end Erdos197Density.Rows

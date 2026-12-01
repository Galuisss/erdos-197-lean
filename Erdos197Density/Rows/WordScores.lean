import Erdos197Density.Rows.Cached
import Erdos197Density.Rows.Metadata
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.BitCount

/-! Complete-row score bounds checked against a generator containing all real prefixes. -/

namespace Erdos197Density.Rows

open scoped BigOperators

def integerWordScore (kind : ScoreKind) (length gap word : ℕ) : ℕ :=
  match kind with
  | .single => 2 * wordDisagreements length gap word
  | .joint => 4 * wordDisagreements length gap word + 8 * wordDisagreements length (2 * gap) word

def fastIntegerWordScore (kind : ScoreKind) (length gap word : ℕ) : ℕ :=
  match kind with
  | .single => 2 * fastWordDisagreements length gap word
  | .joint => 4 * fastWordDisagreements length gap word + 8 * fastWordDisagreements length (2 * gap) word

theorem fastIntegerWordScore_eq (kind : ScoreKind) (length gap word : ℕ) :
    fastIntegerWordScore kind length gap word = integerWordScore kind length gap word := by
  cases kind <;> simp only [fastIntegerWordScore, integerWordScore, fastWordDisagreements_eq]

def trivialWordBound (kind : ScoreKind) (length gap : ℕ) : ℕ :=
  match kind with
  | .single => 2 * (length - gap)
  | .joint => 4 * (length - gap) + 8 * (length - 2 * gap)

theorem wordDisagreements_le (length gap word : ℕ) :
    wordDisagreements length gap word ≤ length - gap := by
  calc
    _ ≤ ∑ _i ∈ Finset.range (length - gap), (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs <;> omega
    _ = length - gap := by simp

theorem integerWordScore_le_trivial (kind : ScoreKind) (length gap word : ℕ) :
    integerWordScore kind length gap word ≤ trivialWordBound kind length gap := by
  have h₁ := wordDisagreements_le length gap word
  have h₂ := wordDisagreements_le length (2 * gap) word
  cases kind <;> simp only [integerWordScore, trivialWordBound] <;> omega

def checkCompleteBound (kind : ScoreKind) (length gap upper : ℕ) : Bool :=
  (metadataWords length).all (fun word => decide (fastIntegerWordScore kind length gap word ≤ upper))

theorem checkCompleteBound_sound {kind : ScoreKind} {length gap upper word : ℕ}
    (hcheck : checkCompleteBound kind length gap upper = true) (hw : RealizableWord length word) :
    integerWordScore kind length gap word ≤ upper := by
  have hs := of_decide_eq_true (List.all_eq_true.mp hcheck word hw.mem_metadata)
  simpa only [fastIntegerWordScore_eq] using hs

theorem score_encodeWord {length : ℕ} (w : Fin length → Bool) (gap : ℕ) :
    score (fun i => some (w i)) gap = 2 * wordDisagreements length gap (encodeWord w) := by
  rw [score_eq_indexScore]
  unfold indexScore wordDisagreements
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hi₀ : i < length := by omega
  have hi₁ : i + gap < length := by omega
  rw [encodeWord_testBit w i hi₀, encodeWord_testBit w (i + gap) hi₁]
  simp only [extend, hi₀, hi₁, ↓reduceDIte, pairScore]
  split_ifs <;> rfl

theorem integerScore_encodeWord {length : ℕ} (w : Fin length → Bool) (gap : ℕ) (kind : ScoreKind) :
    integerScore kind (fun i => some (w i)) gap = integerWordScore kind length gap (encodeWord w) := by
  cases kind
  · exact score_encodeWord w gap
  · simp only [integerScore, jointScore, integerWordScore, score_encodeWord]
    ring

theorem complete_bound_of_check {kind : ScoreKind} {length gap upper : ℕ}
    (hcheck : checkCompleteBound kind length gap upper = true)
    {w : Fin length → Bool} {rank : ℕ → ℕ}
    (ha : Admissible (Set.Iio length) rank) (cut : ℕ)
    (hp : ∀ i : Fin length, w i = true ↔ rank i.val < cut) :
    integerScore kind (fun i => some (w i)) gap ≤ upper := by
  rw [integerScore_encodeWord]
  exact checkCompleteBound_sound hcheck (encodeWord_realizable ha cut hp)

def scoreAt (kind : ScoreKind) (length gap upper : ℕ) (table : WordTable) (index : ℕ) : Bool :=
  decide (fastIntegerWordScore kind length gap (table.entry index).1 ≤ upper)

def checkTableBound (kind : ScoreKind) (length gap upper : ℕ) (table : WordTable) : Bool :=
  (List.range table.size).all (scoreAt kind length gap upper table)

def checkTableBoundRange (kind : ScoreKind) (length gap upper : ℕ) (table : WordTable)
    (start count : ℕ) : Bool :=
  checkRange table.size start count (scoreAt kind length gap upper table)

theorem checkTableBound_of_trivial {kind : ScoreKind} {length gap upper : ℕ} (table : WordTable)
    (h : trivialWordBound kind length gap ≤ upper) : checkTableBound kind length gap upper table = true := by
  apply List.all_eq_true.mpr
  intro index _
  apply decide_eq_true
  rw [fastIntegerWordScore_eq]
  exact (integerWordScore_le_trivial kind length gap (table.entry index).1).trans h

theorem checkTableBound_of_ranges {kind : ScoreKind} {length gap upper step blocks : ℕ} {table : WordTable}
    (hstep : 0 < step) (hcover : table.size ≤ blocks * step)
    (hchecks : ∀ block, block < blocks →
      checkTableBoundRange kind length gap upper table (block * step) step = true) :
    checkTableBound kind length gap upper table = true :=
  rangeChecks_all hstep hcover hchecks

theorem checkTableBound_sound {kind : ScoreKind} {length gap upper word : ℕ} {table : WordTable}
    (hcheck : checkTableBound kind length gap upper table = true)
    (hcomplete : TableComplete length table) (hw : RealizableWord length word) :
    integerWordScore kind length gap word ≤ upper := by
  obtain ⟨index, hindex, hword⟩ := hcomplete.1 word hw
  have hi := of_decide_eq_true (List.all_eq_true.mp hcheck index (List.mem_range.mpr hindex))
  simpa only [fastIntegerWordScore_eq, hword] using hi

theorem complete_bound_of_table_check {kind : ScoreKind} {length gap upper : ℕ} {table : WordTable}
    (hcheck : checkTableBound kind length gap upper table = true)
    (hcomplete : TableComplete length table)
    {w : Fin length → Bool} {rank : ℕ → ℕ}
    (ha : Admissible (Set.Iio length) rank) (cut : ℕ)
    (hp : ∀ i : Fin length, w i = true ↔ rank i.val < cut) :
    integerScore kind (fun i => some (w i)) gap ≤ upper := by
  rw [integerScore_encodeWord]
  exact checkTableBound_sound hcheck hcomplete (encodeWord_realizable ha cut hp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eight_row_joint_checked : checkCompleteBound .joint 8 1 44 = true := by
  decide +kernel

theorem eight_row_joint_bound {w : Fin 8 → Bool} {rank : ℕ → ℕ}
    (ha : Admissible (Set.Iio 8) rank) (cut : ℕ)
    (hp : ∀ i : Fin 8, w i = true ↔ rank i.val < cut) :
    jointScore (fun i => some (w i)) 1 ≤ 44 :=
  complete_bound_of_check eight_row_joint_checked ha cut hp

end Erdos197Density.Rows

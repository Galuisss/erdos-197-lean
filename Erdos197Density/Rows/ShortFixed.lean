import Erdos197Density.Rows.ShortUnary

/-! Fixed hole masks and their semantic assembly into row bounds. -/

namespace Erdos197Density.Rows

open scoped BigOperators

def shortMaskRow (mask : ℕ) (marks : ℕ → Bool) (i : ℕ) : Option Bool :=
  if mask.testBit i then none else some (marks i)

theorem shortMaskRow_present (n mask : ℕ) (marks : ℕ → Bool) :
    present (fun i : Fin n => shortMaskRow mask marks i.val) =
      {i | i < n ∧ mask.testBit i = false} := by
  ext i
  constructor
  · rintro ⟨hi, hsome⟩
    refine ⟨hi, ?_⟩
    cases hb : mask.testBit i <;> simp_all [shortMaskRow]
  · rintro ⟨hi, hb⟩
    exact ⟨hi, by simp [shortMaskRow, hb]⟩

theorem shortMaskRow_holes (mask : ℕ) (marks : ℕ → Bool) :
    (fun i => (shortMaskRow mask marks i).isNone) = mask.testBit := by
  funext i
  cases hb : mask.testBit i <;> simp [shortMaskRow, hb]

def shortMaskCount (n mask : ℕ) : ℕ :=
  (((List.range n).map mask.testBit).map Bool.toNat).sum

def ShortFixedSemanticBound (kind : ScoreKind) (n q upper mask : ℕ) : Prop :=
  ∀ marks rank cut, Admissible {i | i < n ∧ mask.testBit i = false} rank →
    (∀ i : Fin n, mask.testBit i.val = false → (marks i.val = true ↔ rank i.val < cut)) →
    indexIntegerScore kind (shortMaskRow mask marks) n q ≤ upper

theorem fixed_masks_boundForRows {kind : ScoreKind} {n h q upper : ℕ}
    (hc : ∀ mask, mask < 2 ^ n → shortMaskCount n mask = h → ShortFixedSemanticBound kind n q upper mask) :
    BoundForRows kind q n h upper := by
  intro w hw hcount
  obtain ⟨rank, cut, ha, hp⟩ := hw
  let marks := fun i => (w i).getD false
  let mask := encodeWord (fun i : Fin n => (w i.val).isNone)
  have hbits (i : ℕ) (hi : i < n) : mask.testBit i = (w i).isNone := encodeWord_testBit _ _ hi
  have hsame (i : ℕ) (hi : i < n) : shortMaskRow mask marks i = w i := by
    simp only [shortMaskRow, hbits i hi, marks]
    cases w i <;> rfl
  have hfin : (fun i : Fin n => shortMaskRow mask marks i.val) = (fun i : Fin n => w i.val) :=
    funext (fun i => hsame i.val i.isLt)
  have hmaskCount : shortMaskCount n mask = h := by
    have hm : (List.range n).map mask.testBit = (List.range n).map (fun i => (w i).isNone) := by
      apply List.map_congr_left
      intro i hi
      exact hbits i (List.mem_range.mp hi)
    rw [shortMaskCount, hm, shortHoleSum_encode, hcount]
  have hbound := hc mask (encodeWord_lt _) hmaskCount marks rank cut
  have hmaskAdm : Admissible {i | i < n ∧ mask.testBit i = false} rank := by
    rw [← shortMaskRow_present n mask marks, hfin]
    exact ha
  have hmaskPrefix : ∀ i : Fin n, mask.testBit i.val = false → (marks i.val = true ↔ rank i.val < cut) := by
    intro i hi
    have he : w i.val = some (marks i.val) := (hsame i.val i.isLt).symm.trans (by simp [shortMaskRow, hi])
    exact hp i (marks i.val) he
  have hscore := hbound hmaskAdm hmaskPrefix
  rw [indexIntegerScore_congr kind hsame] at hscore
  exact hscore

def shortFixedStateBound (fullOrder : Bool) (kind : ScoreKind) (n q upper mask : ℕ) : Prop :=
  ∀ marks : ℕ → Bool, ∀ comparisons state : ℕ → ℕ → Bool,
    shortUnaryScreen fullOrder n mask.testBit marks comparisons = true →
    shortStateConstraints (shortThresholdTarget kind upper) (shortWeightedTerms kind n q mask.testBit marks) state = true →
    state 0 (shortThresholdTarget kind upper) = false

theorem shortFixedStateBound_sound {fullOrder : Bool} {kind : ScoreKind} {n q upper mask : ℕ}
    (hc : shortFixedStateBound fullOrder kind n q upper mask) (hn : n ≤ 63) :
    ShortFixedSemanticBound kind n q upper mask := by
  intro marks rank cut ha hp
  let row := shortMaskRow mask marks
  have haRow : Admissible (present (fun i : Fin n => row i.val)) rank := by
    rw [shortMaskRow_present]
    exact ha
  have hpRow : IsPrefix (fun i : Fin n => row i.val) rank cut := by
    intro i b hb
    by_cases hi : mask.testBit i.val = false
    · have he : b = marks i.val := by simpa only [row, shortMaskRow, hi, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] using hb.symm
      simpa only [he] using hp i hi
    · have hi' : mask.testBit i.val = true := by cases hbit : mask.testBit i.val <;> simp_all
      simp [row, shortMaskRow, hi'] at hb
  let actualMarks := fun i => (row i).getD false
  let terms := shortWeightedTerms kind n q mask.testBit actualMarks
  let cap := shortThresholdTarget kind upper
  let state := fun i target => weightedAtLeast (terms.drop i) target
  have hs := shortUnaryScreen_of_prefix fullOrder hn haRow hpRow
  rw [shortMaskRow_holes] at hs
  have hcState : shortStateConstraints cap terms state = true :=
    (shortStateConstraints_spec _ _ _).mpr (weightedThresholdModel_canonical terms cap)
  have hb := hc actualMarks (fun x y => decide (rank x < rank y)) state hs hcState
  have hvalue := (weightedThreshold_false_spec terms cap).mp hb
  change weightedSum (shortWeightedTerms kind n q mask.testBit (fun i => (row i).getD false)) < cap at hvalue
  rw [← shortMaskRow_holes mask marks, shortWeightedTerms_encode] at hvalue
  exact shortWeightedValue_bound hvalue

end Erdos197Density.Rows

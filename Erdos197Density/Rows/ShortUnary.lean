import Erdos197Density.Rows.ShortReflection
import Erdos197Density.Rows.ShortThreshold

/-! Weighted threshold circuits for genuine short-row scores. -/

namespace Erdos197Density.Rows

open scoped BigOperators

def shortPairTerms (shift : ℕ) (holes marks : ℕ → Bool) (i j : ℕ) : List (Bool × ℕ) :=
  let incident := holes i || holes j
  let discord := !incident && (marks i ^^ marks j)
  [(incident, 2 ^ shift), (discord, 2 ^ (shift + 1))]

theorem shortPairTerms_encode (shift : ℕ) (w : ℕ → Option Bool) (i j : ℕ) :
    weightedSum (shortPairTerms shift (fun k => (w k).isNone) (fun k => (w k).getD false) i j) =
      2 ^ shift * pairScore (w i) (w j) := by
  rcases hwi : w i with _ | (_ | _) <;> rcases hwj : w j with _ | (_ | _) <;>
    simp [shortPairTerms, weightedSum, hwi, hwj, pairScore, pow_succ]

def shortGapTerms (n q shift : ℕ) (holes marks : ℕ → Bool) : List (Bool × ℕ) :=
  (List.range (n - q)).flatMap (fun i => shortPairTerms shift holes marks i (i + q))

theorem weightedSum_append (as bs : List (Bool × ℕ)) :
    weightedSum (as ++ bs) = weightedSum as + weightedSum bs := by
  induction as with
  | nil => simp [weightedSum]
  | cons a as ih => simp only [List.cons_append, weightedSum, ih]; omega

theorem shortGapTerms_encode (n q shift : ℕ) (w : ℕ → Option Bool) :
    weightedSum (shortGapTerms n q shift (fun i => (w i).isNone) (fun i => (w i).getD false)) =
      2 ^ shift * indexScore w n q := by
  have hsum (size : ℕ) : weightedSum ((List.range size).flatMap (fun i =>
      shortPairTerms shift (fun k => (w k).isNone) (fun k => (w k).getD false) i (i + q))) =
      2 ^ shift * (∑ i ∈ Finset.range size, pairScore (w i) (w (i + q))) := by
    induction size with
    | zero => simp [weightedSum]
    | succ size ih =>
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, weightedSum_append, ih, shortPairTerms_encode, Finset.sum_range_succ, Nat.mul_add]
  exact hsum (n - q)

def shortWeightedTerms (kind : ScoreKind) (n q : ℕ) (holes marks : ℕ → Bool) : List (Bool × ℕ) :=
  match kind with
  | .single => shortGapTerms n q 0 holes marks
  | .joint => shortGapTerms n q 0 holes marks ++ shortGapTerms n (2 * q) 1 holes marks

def shortWeightedValue (kind : ScoreKind) (w : ℕ → Option Bool) (n q : ℕ) : ℕ :=
  match kind with
  | .single => indexScore w n q
  | .joint => indexScore w n q + 2 * indexScore w n (2 * q)

theorem shortWeightedTerms_encode (kind : ScoreKind) (n q : ℕ) (w : ℕ → Option Bool) :
    weightedSum (shortWeightedTerms kind n q (fun i => (w i).isNone) (fun i => (w i).getD false)) =
      shortWeightedValue kind w n q := by
  cases kind <;> simp [shortWeightedTerms, weightedSum_append, shortGapTerms_encode, shortWeightedValue]

def shortThresholdTarget (kind : ScoreKind) (upper : ℕ) : ℕ :=
  match kind with
  | .single => upper + 1
  | .joint => upper / 2 + 1

theorem shortWeightedValue_bound {kind : ScoreKind} {n q upper : ℕ} {w : ℕ → Option Bool}
    (h : shortWeightedValue kind w n q < shortThresholdTarget kind upper) :
    indexIntegerScore kind w n q ≤ upper := by
  cases kind <;> simp only [shortWeightedValue, shortThresholdTarget, indexIntegerScore, indexJointScore] at * <;> omega

def shortThresholdBound (kind : ScoreKind) (n h q upper : ℕ) : Prop :=
  ∀ holes marks : ℕ → Bool, ∀ comparisons : ℕ → ℕ → Bool,
    shortExactly ((List.range n).map holes) h = true →
    (shortPrefixScreen n holes marks comparisons && shortReflectionScreen n holes comparisons) = true →
    weightedAtLeast (shortWeightedTerms kind n q holes marks) (shortThresholdTarget kind upper) = false

theorem shortThresholdBound_sound {kind : ScoreKind} {n h q upper : ℕ}
    (hc : shortThresholdBound kind n h q upper) (hn : n ≤ 63) :
    BoundForRows kind q n h upper := by
  intro w hw hholes
  obtain ⟨rank, cut, ha, hp⟩ := hw
  have hb := hc (fun i => (w i).isNone) (fun i => (w i).getD false)
    (fun x y => decide (rank x < rank y)) (shortExactly_of_count hholes)
    (Bool.and_eq_true_iff.mpr ⟨shortPrefixScreen_of_prefix hn ha hp, shortReflectionScreen_of_prefix hn ha⟩)
  have hvalue := (weightedThreshold_false_spec _ _).mp hb
  rw [shortWeightedTerms_encode] at hvalue
  exact shortWeightedValue_bound hvalue

def shortStateStep (output tail bit skip : Bool) : Bool :=
  (!tail || output) && (!bit || !skip || output) &&
    (!output || tail || bit) && (!output || tail || skip)

theorem shortStateStep_spec (output tail bit skip : Bool) :
    shortStateStep output tail bit skip = true ↔ output = (tail || (bit && skip)) := by
  cases output <;> cases tail <;> cases bit <;> cases skip <;> decide

def shortStateTerminal (target : ℕ) (output : Bool) : Bool :=
  if target = 0 then output else !output

theorem shortStateTerminal_spec (target : ℕ) (output : Bool) :
    shortStateTerminal target output = true ↔ output = decide (target = 0) := by
  by_cases ht : target = 0 <;> cases output <;> simp [shortStateTerminal, ht]

def shortStateClause (target : ℕ) (output tail bit skip : Bool) : Bool :=
  if target = 0 then output else shortStateStep output tail bit skip

theorem shortStateClause_spec (target : ℕ) (output tail bit skip : Bool) :
    shortStateClause target output tail bit skip = true ↔
      output = (if target = 0 then true else tail || (bit && skip)) := by
  by_cases ht : target = 0 <;> simp [shortStateClause, ht, shortStateStep_spec]

def shortStateConstraints (cap : ℕ) : List (Bool × ℕ) → (ℕ → ℕ → Bool) → Bool
  | [], state =>
    (List.range (cap + 1)).all (fun target => shortStateTerminal target (state 0 target))
  | (bit, weight) :: terms, state =>
    (List.range (cap + 1)).all (fun target => shortStateClause target
      (state 0 target) (state 1 target) bit (state 1 (target - weight))) &&
    shortStateConstraints cap terms (fun i target => state (i + 1) target)

private theorem short_all_le (cap : ℕ) (p : ℕ → Bool) :
    (List.range (cap + 1)).all p = true ↔ ∀ target, target ≤ cap → p target = true := by
  simp only [List.all_eq_true, List.mem_range]
  constructor <;> intro h target ht <;> exact h target (by omega)

theorem shortStateConstraints_spec (cap : ℕ) (terms : List (Bool × ℕ)) (state : ℕ → ℕ → Bool) :
    shortStateConstraints cap terms state = true ↔ WeightedThresholdModel cap terms state := by
  induction terms generalizing state with
  | nil => simp only [shortStateConstraints, WeightedThresholdModel, short_all_le, shortStateTerminal_spec]
  | cons term terms ih =>
    obtain ⟨bit, weight⟩ := term
    simp only [shortStateConstraints, WeightedThresholdModel, Bool.and_eq_true, short_all_le,
      shortStateClause_spec, ih]

def shortUnaryScreen (fullOrder : Bool) (n : ℕ) (holes marks : ℕ → Bool)
    (comparisons : ℕ → ℕ → Bool) : Bool :=
  (if fullOrder then shortRawScreen n holes marks comparisons else shortPrefixScreen n holes marks comparisons) &&
    shortReflectionScreen n holes comparisons

theorem shortUnaryScreen_of_prefix {n : ℕ} {w : ℕ → Option Bool} {rank : ℕ → ℕ} {cut : ℕ}
    (fullOrder : Bool) (hn : n ≤ 63) (ha : Admissible (present (fun i : Fin n => w i.val)) rank)
    (hp : IsPrefix (fun i : Fin n => w i.val) rank cut) :
    shortUnaryScreen fullOrder n (fun i => (w i).isNone) (fun i => (w i).getD false)
      (fun x y => decide (rank x < rank y)) = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · cases fullOrder
    · exact shortPrefixScreen_of_prefix hn ha hp
    · exact shortRawScreen_of_prefix hn ha hp
  · exact shortReflectionScreen_of_prefix hn ha

def shortStateBound (fullOrder : Bool) (kind : ScoreKind) (n h q upper : ℕ) : Prop :=
  ∀ holes marks : ℕ → Bool, ∀ comparisons state : ℕ → ℕ → Bool,
    shortExactly ((List.range n).map holes) h = true →
    shortUnaryScreen fullOrder n holes marks comparisons = true →
    shortStateConstraints (shortThresholdTarget kind upper) (shortWeightedTerms kind n q holes marks) state = true →
    state 0 (shortThresholdTarget kind upper) = false

theorem shortStateBound_sound {fullOrder : Bool} {kind : ScoreKind} {n h q upper : ℕ}
    (hc : shortStateBound fullOrder kind n h q upper) (hn : n ≤ 63) :
    BoundForRows kind q n h upper := by
  intro w hw hholes
  obtain ⟨rank, cut, ha, hp⟩ := hw
  let terms := shortWeightedTerms kind n q (fun i => (w i).isNone) (fun i => (w i).getD false)
  let cap := shortThresholdTarget kind upper
  let state := fun i target => weightedAtLeast (terms.drop i) target
  have hconstraints : shortStateConstraints cap terms state = true :=
    (shortStateConstraints_spec _ _ _).mpr (weightedThresholdModel_canonical terms cap)
  have hb := hc (fun i => (w i).isNone) (fun i => (w i).getD false)
    (fun x y => decide (rank x < rank y)) state (shortExactly_of_count hholes)
    (shortUnaryScreen_of_prefix fullOrder hn ha hp) hconstraints
  have hvalue := (weightedThreshold_false_spec terms cap).mp hb
  rw [shortWeightedTerms_encode] at hvalue
  exact shortWeightedValue_bound hvalue

def shortStatePropagation (cap : ℕ) : List (Bool × ℕ) → (ℕ → ℕ → Bool) → Bool
  | [], _ => true
  | (bit, weight) :: terms, state =>
    (List.range (cap + 1)).all (fun target =>
      !bit || !state 0 target || state 1 (target - weight)) &&
    shortStatePropagation cap terms (fun i target => state (i + 1) target)

theorem shortStatePropagation_canonical (terms : List (Bool × ℕ)) (cap : ℕ) :
    shortStatePropagation cap terms (fun i target => weightedAtLeast (terms.drop i) target) = true := by
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    obtain ⟨bit, weight⟩ := term
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro target _
      simp only [List.drop_zero, List.drop_succ_cons]
      by_cases hb : bit = true
      · by_cases ht : weightedAtLeast ((bit, weight) :: terms) target = true
        · have hs := (weightedThreshold_spec _ _).mp ht
          simp only [weightedSum, hb, Bool.toNat_true, Nat.mul_one] at hs
          have htail := (weightedThreshold_spec terms (target - weight)).mpr (by omega)
          simp only [hb, htail, Bool.not_true, Bool.false_or, Bool.or_true]
        · have hf := Bool.eq_false_of_not_eq_true ht
          simp only [hf, Bool.not_false, Bool.or_true, Bool.true_or]
      · have hf := Bool.eq_false_of_not_eq_true hb
        simp only [hf, Bool.not_false, Bool.true_or]
    · simpa only [List.drop_succ_cons] using ih

end Erdos197Density.Rows

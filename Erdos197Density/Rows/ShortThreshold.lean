import Erdos197Density.Rows.ShortBinary

/-! Weighted Boolean thresholds and their sequential counter semantics. -/

namespace Erdos197Density.Rows

def weightedSum : List (Bool × ℕ) → ℕ
  | [] => 0
  | (bit, weight) :: terms => weight * bit.toNat + weightedSum terms

def weightedAtLeast : List (Bool × ℕ) → ℕ → Bool
  | _, 0 => true
  | [], _ + 1 => false
  | (bit, weight) :: terms, target + 1 =>
      weightedAtLeast terms (target + 1) || (bit && weightedAtLeast terms (target + 1 - weight))

theorem weightedThreshold_spec (terms : List (Bool × ℕ)) (target : ℕ) :
    weightedAtLeast terms target = true ↔ target ≤ weightedSum terms := by
  induction terms generalizing target with
  | nil => cases target <;> simp [weightedAtLeast, weightedSum]
  | cons term terms ih =>
    obtain ⟨bit, weight⟩ := term
    cases target <;> cases bit <;> simp [weightedAtLeast, weightedSum, ih] <;> omega

theorem weightedThreshold_false_spec (terms : List (Bool × ℕ)) (target : ℕ) :
    weightedAtLeast terms target = false ↔ weightedSum terms < target := by
  constructor
  · intro hf
    by_contra h
    have ht := (weightedThreshold_spec terms target).mpr (by omega)
    rw [hf] at ht
    contradiction
  · intro h
    apply Bool.eq_false_of_not_eq_true
    intro ht
    have := (weightedThreshold_spec terms target).mp ht
    omega

theorem weightedThreshold_bound_spec (terms : List (Bool × ℕ)) (upper : ℕ) :
    weightedAtLeast terms (upper + 1) = false ↔ weightedSum terms ≤ upper := by
  rw [weightedThreshold_false_spec]
  omega

theorem weightedSum_eq_sum (terms : List (Bool × ℕ)) :
    weightedSum terms = (terms.map (fun term => term.2 * term.1.toNat)).sum := by
  induction terms with
  | nil => rfl
  | cons term terms ih => simp only [weightedSum, List.map_cons, List.sum_cons, ih]

def WeightedThresholdModel (cap : ℕ) : List (Bool × ℕ) → (ℕ → ℕ → Bool) → Prop
  | [], state => ∀ target, target ≤ cap → state 0 target = decide (target = 0)
  | (bit, weight) :: terms, state =>
      (∀ target, target ≤ cap → state 0 target =
        if target = 0 then true else state 1 target || (bit && state 1 (target - weight))) ∧
      WeightedThresholdModel cap terms (fun i target => state (i + 1) target)

def weightedThresholdConstraints (cap : ℕ) : List (Bool × ℕ) → (ℕ → ℕ → Bool) → Bool
  | [], state =>
      (List.range (cap + 1)).all (fun target => state 0 target == decide (target = 0))
  | (bit, weight) :: terms, state =>
      (List.range (cap + 1)).all (fun target => state 0 target ==
        (if target = 0 then true else state 1 target || (bit && state 1 (target - weight)))) &&
      weightedThresholdConstraints cap terms (fun i target => state (i + 1) target)

private theorem weightedThreshold_all_spec (cap : ℕ) (f g : ℕ → Bool) :
    (List.range (cap + 1)).all (fun target => f target == g target) = true ↔
      ∀ target, target ≤ cap → f target = g target := by
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor <;> intro h target ht <;> exact h target (by omega)

theorem weightedThresholdConstraints_spec (terms : List (Bool × ℕ)) (cap : ℕ)
    (state : ℕ → ℕ → Bool) :
    weightedThresholdConstraints cap terms state = true ↔ WeightedThresholdModel cap terms state := by
  induction terms generalizing state with
  | nil => exact weightedThreshold_all_spec cap _ _
  | cons term terms ih =>
    obtain ⟨bit, weight⟩ := term
    simp only [weightedThresholdConstraints, WeightedThresholdModel, Bool.and_eq_true,
      weightedThreshold_all_spec, ih]

theorem weightedThresholdModel_value (terms : List (Bool × ℕ)) (cap : ℕ)
    (state : ℕ → ℕ → Bool) (hmodel : WeightedThresholdModel cap terms state)
    (target : ℕ) (htarget : target ≤ cap) :
    state 0 target = weightedAtLeast terms target := by
  induction terms generalizing state target with
  | nil =>
    rw [hmodel target htarget]
    cases target <;> simp [weightedAtLeast]
  | cons term terms ih =>
    obtain ⟨bit, weight⟩ := term
    obtain ⟨hrow, htail⟩ := hmodel
    rw [hrow target htarget]
    cases target with
    | zero => simp [weightedAtLeast]
    | succ target =>
      have h₀ := ih (fun i t => state (i + 1) t) htail (target + 1) htarget
      have h₁ := ih (fun i t => state (i + 1) t) htail (target + 1 - weight)
        ((Nat.sub_le _ _).trans htarget)
      simp only [Nat.zero_add] at h₀ h₁
      simp only [Nat.succ_ne_zero, ↓reduceIte, h₀, h₁, weightedAtLeast]

theorem weightedThresholdModel_canonical (terms : List (Bool × ℕ)) (cap : ℕ) :
    WeightedThresholdModel cap terms (fun i target => weightedAtLeast (terms.drop i) target) := by
  induction terms with
  | nil =>
    intro target _
    cases target <;> simp [weightedAtLeast]
  | cons term terms ih =>
    obtain ⟨bit, weight⟩ := term
    constructor
    · intro target _
      cases target <;> simp [weightedAtLeast]
    · simpa only [List.drop_succ_cons] using ih

theorem weightedThresholdConstraints_output (terms : List (Bool × ℕ)) (cap : ℕ)
    (state : ℕ → ℕ → Bool) (hconstraints : weightedThresholdConstraints cap terms state = true)
    (target : ℕ) (htarget : target ≤ cap) :
    state 0 target = true ↔ target ≤ weightedSum terms := by
  rw [weightedThresholdModel_value terms cap state
    ((weightedThresholdConstraints_spec terms cap state).mp hconstraints) target htarget]
  exact weightedThreshold_spec terms target

theorem weightedThresholdConstraints_exists (terms : List (Bool × ℕ)) (cap target : ℕ)
    (htarget : target ≤ cap) :
    (∃ state, weightedThresholdConstraints cap terms state = true ∧ state 0 target = true) ↔
      target ≤ weightedSum terms := by
  constructor
  · rintro ⟨state, hs, ht⟩
    exact (weightedThresholdConstraints_output terms cap state hs target htarget).mp ht
  · intro hsum
    refine ⟨fun i t => weightedAtLeast (terms.drop i) t, ?_, ?_⟩
    · exact (weightedThresholdConstraints_spec terms cap _).mpr (weightedThresholdModel_canonical terms cap)
    · simpa only [List.drop_zero] using (weightedThreshold_spec terms target).mpr hsum

abbrev WeightedThresholdState (terms : List (Bool × ℕ)) (cap : ℕ) :=
  Fin (terms.length + 1) × Fin (cap + 1)

theorem weightedThreshold_state_count (terms : List (Bool × ℕ)) (cap : ℕ) :
    Fintype.card (WeightedThresholdState terms cap) = (terms.length + 1) * (cap + 1) := by
  simp [WeightedThresholdState]

end Erdos197Density.Rows

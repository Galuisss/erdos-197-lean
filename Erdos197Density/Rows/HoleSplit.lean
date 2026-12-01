import Erdos197Density.Rows.Recurrence

/-! The fair-score inequality obtained by cutting at a hole. -/

namespace Erdos197Density.Rows

open scoped BigOperators

theorem pairScore_le_two (a b : Option Bool) : pairScore a b ≤ 2 := by
  cases a <;> cases b <;> simp [pairScore]
  split_ifs <;> omega

def incidentCharge (position gap start : ℕ) : ℕ :=
  if start = position ∨ start + gap = position then 1 else 0

theorem pairScore_incident_le (w : ℕ → Option Bool) (position gap start : ℕ)
    (hhole : w position = none) :
    pairScore (w start) (w (start + gap)) + incidentCharge position gap start ≤ 2 := by
  unfold incidentCharge
  split_ifs with hincident
  · rcases hincident with h | h
    · rw [h, hhole]
      simp [pairScore]
    · rw [h, hhole]
      cases w start <;> simp [pairScore]
  · simpa using pairScore_le_two (w start) (w (start + gap))

theorem indexScore_cut (w : ℕ → Option Bool) (length position gap : ℕ) (hposition : position < length) :
    indexScore w length gap = indexScore w position gap +
      (∑ start ∈ Finset.Ico (position - gap) (min (position + 1) (length - gap)),
        pairScore (w start) (w (start + gap))) +
      indexScore (fun i => w (position + 1 + i)) (length - position - 1) gap := by
  let score := fun start => pairScore (w start) (w (start + gap))
  have hleft : position - gap ≤ length - gap := by omega
  have hmiddle : position - gap ≤ min (position + 1) (length - gap) := by omega
  have hright : min (position + 1) (length - gap) ≤ length - gap := min_le_right _ _
  have hsplit := (Finset.sum_range_add_sum_Ico score hleft).symm
  rw [← Finset.sum_Ico_consecutive score hmiddle hright] at hsplit
  have htail : (∑ start ∈ Finset.Ico (min (position + 1) (length - gap)) (length - gap), score start) =
      indexScore (fun i => w (position + 1 + i)) (length - position - 1) gap := by
    by_cases hshort : length - gap ≤ position + 1
    · have hcount : length - position - 1 - gap = 0 := by omega
      simp [min_eq_right hshort, indexScore, hcount]
    · rw [min_eq_left (by omega), Finset.sum_Ico_eq_sum_range]
      have hcount : length - gap - (position + 1) = length - position - 1 - gap := by omega
      simp [indexScore, score, hcount, Nat.add_assoc]
  rw [htail] at hsplit
  simpa only [indexScore, score, Nat.add_assoc] using hsplit

theorem incidentCharge_sum (length position gap : ℕ) (hposition : position < length) (hgap : 0 < gap) :
    (∑ start ∈ Finset.Ico (position - gap) (min (position + 1) (length - gap)),
      incidentCharge position gap start) =
      (if gap ≤ position then 1 else 0) + (if position + gap < length then 1 else 0) := by
  let interval := Finset.Ico (position - gap) (min (position + 1) (length - gap))
  have hpoint (start : ℕ) : incidentCharge position gap start =
      (if start = position then 1 else 0) + (if start + gap = position then 1 else 0) := by
    unfold incidentCharge
    split_ifs <;> omega
  have hright : (∑ start ∈ interval, if start = position then (1 : ℕ) else 0) =
      if position + gap < length then 1 else 0 := by
    rw [Finset.sum_ite_eq']
    have hm : position ∈ interval ↔ position + gap < length := by
      simp only [interval, Finset.mem_Ico]
      omega
    simp only [hm]
  have hleft : (∑ start ∈ interval, if start + gap = position then (1 : ℕ) else 0) =
      if gap ≤ position then 1 else 0 := by
    by_cases hle : gap ≤ position
    · have heq (start : ℕ) : start + gap = position ↔ start = position - gap := by omega
      simp_rw [heq]
      rw [Finset.sum_ite_eq']
      have hm : position - gap ∈ interval := by
        simp only [interval, Finset.mem_Ico]
        omega
      simp [hle, hm]
    · have hne (start : ℕ) : start + gap ≠ position := by omega
      simp [hle, hne]
  calc
    _ = (∑ start ∈ interval, ((if start = position then (1 : ℕ) else 0) +
        (if start + gap = position then 1 else 0))) := Finset.sum_congr rfl (fun start _ => hpoint start)
    _ = _ := by rw [Finset.sum_add_distrib, hright, hleft, Nat.add_comm]

theorem crossing_count (length position gap : ℕ) (hposition : position < length) :
    min (position + 1) (length - gap) - (position - gap) =
      (length - gap) - (position - gap) - (length - position - 1 - gap) := by
  by_cases hshort : length - gap ≤ position + 1
  · rw [min_eq_right hshort]
    omega
  · rw [min_eq_left (by omega)]
    omega

theorem indexScore_hole_split (w : ℕ → Option Bool) (length position gap : ℕ)
    (hposition : position < length) (hgap : 0 < gap) (hhole : w position = none) :
    indexScore w length gap +
        ((if gap ≤ position then 1 else 0) + (if gap ≤ length - position - 1 then 1 else 0)) ≤
      indexScore w position gap +
        indexScore (fun i => w (position + 1 + i)) (length - position - 1) gap +
        2 * ((length - gap) - (position - gap) - (length - position - 1 - gap)) := by
  let interval := Finset.Ico (position - gap) (min (position + 1) (length - gap))
  have hcross : (∑ start ∈ interval, pairScore (w start) (w (start + gap))) +
      (∑ start ∈ interval, incidentCharge position gap start) ≤
        2 * (min (position + 1) (length - gap) - (position - gap)) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _start ∈ interval, (2 : ℕ) :=
        Finset.sum_le_sum (fun start _ => pairScore_incident_le w position gap start hhole)
      _ = _ := by simp [interval, Nat.mul_comm]
  have hcharge := incidentCharge_sum length position gap hposition hgap
  have hdecomp := indexScore_cut w length position gap hposition
  have hcount := crossing_count length position gap hposition
  have hright : (position + gap < length) ↔ gap ≤ length - position - 1 := by omega
  simp only [hright] at hcharge
  change (∑ start ∈ interval, incidentCharge position gap start) = _ at hcharge
  change indexScore w length gap = indexScore w position gap +
    (∑ start ∈ interval, pairScore (w start) (w (start + gap))) + _ at hdecomp
  omega

theorem indexJointScore_hole_split (w : ℕ → Option Bool) (length position gap : ℕ)
    (hposition : position < length) (hgap : 0 < gap) (hhole : w position = none) :
    indexJointScore w length gap +
        2 * ((if gap ≤ position then 1 else 0) + (if gap ≤ length - position - 1 then 1 else 0)) +
        4 * ((if 2 * gap ≤ position then 1 else 0) + (if 2 * gap ≤ length - position - 1 then 1 else 0)) ≤
      indexJointScore w position gap +
        indexJointScore (fun i => w (position + 1 + i)) (length - position - 1) gap +
        4 * ((length - gap) - (position - gap) - (length - position - 1 - gap)) +
        8 * ((length - 2 * gap) - (position - 2 * gap) - (length - position - 1 - 2 * gap)) := by
  have h₁ := indexScore_hole_split w length position gap hposition hgap hhole
  have h₂ := indexScore_hole_split w length position (2 * gap) hposition (by omega) hhole
  unfold indexJointScore
  omega

def indexHoleCount (w : ℕ → Option Bool) (length : ℕ) : ℕ :=
  ∑ index ∈ Finset.range length, if w index = none then 1 else 0

theorem indexHoleCount_cut (w : ℕ → Option Bool) (length position : ℕ)
    (hposition : position < length) (hhole : w position = none) :
    indexHoleCount w length = indexHoleCount w position + 1 +
      indexHoleCount (fun i => w (position + 1 + i)) (length - position - 1) := by
  have he : length = position + 1 + (length - position - 1) := by omega
  have hs := Finset.sum_range_add (fun index => if w index = none then (1 : ℕ) else 0)
    (position + 1) (length - position - 1)
  rw [← he, Finset.sum_range_succ] at hs
  simpa only [indexHoleCount, hhole, ↓reduceIte] using hs

theorem indexHoleCount_first_hole (w : ℕ → Option Bool) (length position : ℕ)
    (hposition : position < length) (hhole : w position = none)
    (hfirst : ∀ i, i < position → w i ≠ none) :
    indexHoleCount w length = 1 +
      indexHoleCount (fun i => w (position + 1 + i)) (length - position - 1) := by
  have hzero : indexHoleCount w position = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [hfirst i (Finset.mem_range.mp hi)]
  simpa only [hzero, zero_add] using indexHoleCount_cut w length position hposition hhole

theorem holeCount_eq_indexHoleCount {length : ℕ} (w : Row length) :
    holeCount w = indexHoleCount (extend w) length := by
  unfold holeCount indexHoleCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_bij (fun i _ => i.val)
  · intro i _
    exact Finset.mem_range.mpr i.isLt
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro i hi
    exact ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩
  · intro i _
    rw [extend_apply]

theorem indexHoleCount_le_length (w : ℕ → Option Bool) (length : ℕ) :
    indexHoleCount w length ≤ length := by
  calc
    _ ≤ ∑ _index ∈ Finset.range length, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro index _
      split_ifs <;> omega
    _ = length := by simp

/-- The first-hole position lies in the precise range used by the row recurrence. -/
theorem exists_first_hole (w : ℕ → Option Bool) (length : ℕ)
    (hpositive : 0 < indexHoleCount w length) :
    ∃ position, position < length ∧ w position = none ∧
      (∀ i, i < position → w i ≠ none) ∧ position + indexHoleCount w length ≤ length := by
  classical
  have hex : ∃ position, position < length ∧ w position = none := by
    by_contra hnone
    push Not at hnone
    have hzero : indexHoleCount w length = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [hnone i (Finset.mem_range.mp hi)]
    omega
  let position := Nat.find hex
  have hposition : position < length ∧ w position = none := Nat.find_spec hex
  have hfirst : ∀ i, i < position → w i ≠ none := by
    intro i hi he
    exact Nat.find_min hex hi ⟨hi.trans hposition.1, he⟩
  refine ⟨position, hposition.1, hposition.2, hfirst, ?_⟩
  have hcount := indexHoleCount_first_hole w length position hposition.1 hposition.2 hfirst
  have hbound := indexHoleCount_le_length (fun i => w (position + 1 + i)) (length - position - 1)
  omega

end Erdos197Density.Rows

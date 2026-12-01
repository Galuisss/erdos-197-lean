import Erdos197Density.Rows.Convolution

/-! Local rules for checked arbitrary-row bounds. -/

namespace Erdos197Density.Rows

open scoped BigOperators

abbrev RowBoundTable := ScoreKind → ℕ → ℕ → ℕ → ℕ

theorem indexScore_le_trivial (w : ℕ → Option Bool) (length gap : ℕ) :
    indexScore w length gap ≤ 2 * (length - gap) := by
  calc
    _ ≤ ∑ _i ∈ Finset.range (length - gap), (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      exact pairScore_le_two _ _
    _ = _ := by simp [Nat.mul_comm]

theorem trivial_boundForRows (kind : ScoreKind) (gap length holes : ℕ) :
    BoundForRows kind gap length holes (trivialWordBound kind length gap) := by
  intro w _ _
  cases kind
  · exact indexScore_le_trivial w length gap
  · have h₁ := indexScore_le_trivial w length gap
    have h₂ := indexScore_le_trivial w length (2 * gap)
    simp only [indexIntegerScore, indexJointScore, trivialWordBound]
    omega

theorem boundForRows_mono {kind : ScoreKind} {gap length holes lower upper : ℕ}
    (hbound : BoundForRows kind gap length holes lower) (hle : lower ≤ upper) :
    BoundForRows kind gap length holes upper :=
  fun w hw hh => (hbound w hw hh).trans hle

theorem firstHoleBound_valid_right {kind : ScoreKind} {gap length holes : ℕ}
    {full : ℕ → ℕ} {upper : ℕ → ℕ → ℕ} (hgap : 0 < gap) (hholes : 0 < holes)
    (hfull : ∀ size, size < length → BoundForRows kind gap size 0 (full size))
    (hright : ∀ size, size < length →
      BoundForRows kind gap size (holes - 1) (upper size (holes - 1))) :
    BoundForRows kind gap length holes (firstHoleBound kind gap full upper length holes) := by
  let fallback := fun size h => if h = holes - 1 then upper size h else trivialWordBound kind size gap
  have hfallback (size : ℕ) (hsize : size < length) (h : ℕ) :
      BoundForRows kind gap size h (fallback size h) := by
    by_cases he : h = holes - 1
    · simpa only [fallback, he, ↓reduceIte] using hright size hsize
    · simpa only [fallback, he, ↓reduceIte] using trivial_boundForRows kind gap size h
  have h := firstHoleBound_valid hgap hholes hfull hfallback
  simpa only [firstHoleBound, fallback, ↓reduceIte] using h

theorem firstHole_rule_valid {kind : ScoreKind} {gap length holes upper : ℕ}
    {full : ℕ → ℕ} {table : ℕ → ℕ → ℕ} (hgap : 0 < gap) (hholes : 0 < holes)
    (hfull : ∀ size, size < length → BoundForRows kind gap size 0 (full size))
    (hright : ∀ size, size < length →
      BoundForRows kind gap size (holes - 1) (table size (holes - 1)))
    (hcheck : ∀ position, position ≤ length - holes →
      full position + table (length - position - 1) (holes - 1) +
        holeCrossCost kind length position gap - holePenalty kind length position gap ≤ upper) :
    BoundForRows kind gap length holes upper := by
  apply boundForRows_mono (firstHoleBound_valid_right hgap hholes hfull hright)
  apply Finset.sup_le
  intro position hp
  exact hcheck position (by have := Finset.mem_range.mp hp; omega)

theorem complete_split_rule_valid {gap length starts upper : ℕ} {table : ℕ → ℕ}
    (hstarts : 0 < starts) (hleft : gap + starts ≤ length)
    (hfullLeft : BoundForRows .single gap (gap + starts) 0 (table (gap + starts)))
    (hfullRight : BoundForRows .single gap (length - starts) 0 (table (length - starts)))
    (hcheck : table (gap + starts) + table (length - starts) ≤ upper) :
    BoundForRows .single gap length 0 upper := by
  intro w hw hh
  have hnone := (indexHoleCount_zero_iff w length).mp hh
  have hleftCount : indexHoleCount w (gap + starts) = 0 :=
    (indexHoleCount_zero_iff _ _).mpr (fun i hi => hnone i (by omega))
  have hrightCount : indexHoleCount (fun i => w (starts + i)) (length - starts) = 0 :=
    (indexHoleCount_zero_iff _ _).mpr (fun i hi => hnone _ (by omega))
  have hbLeft := hfullLeft w (hw.take _ hleft) hleftCount
  have hbRight := hfullRight _ (hw.drop starts (length - starts) (by omega)) hrightCount
  have he : gap + starts + (length - starts - gap) = length := by omega
  have hr : gap + (length - starts - gap) = length - starts := by omega
  have hs := indexScore_le_of_split w gap starts (length - starts - gap) _ _ hbLeft
    (by simpa only [hr, indexIntegerScore] using hbRight)
  rw [he] at hs
  exact hs.trans hcheck

end Erdos197Density.Rows

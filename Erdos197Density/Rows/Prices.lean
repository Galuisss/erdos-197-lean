import Erdos197Density.Rows.Bounds

/-! Integer hole prices and their fair-mark expectation interpretation. -/

namespace Erdos197Density.Rows

open scoped BigOperators

def checkPrice (upper : ℕ → ℕ) (cap intercept price : ℕ) : Bool :=
  (List.range (cap + 1)).all (fun holes => decide (2 * upper holes ≤ intercept + price * holes))

theorem checkPrice_sound {upper : ℕ → ℕ} {cap intercept price : ℕ}
    (h : checkPrice upper cap intercept price = true) :
    ∀ holes, holes ≤ cap → 2 * upper holes ≤ intercept + price * holes := by
  intro holes hholes
  exact of_decide_eq_true (List.all_eq_true.mp h holes (List.mem_range.mpr (by omega)))

theorem price_bound {kind : ScoreKind} {gap length cap intercept price : ℕ} {upper : ℕ → ℕ}
    (hcheck : checkPrice upper cap intercept price = true)
    (hrows : ∀ holes, holes ≤ cap → BoundForRows kind gap length holes (upper holes))
    (htail : ∀ w, RealizableRow length w → cap < indexHoleCount w length →
      indexIntegerScore kind w length gap ≤ upper cap)
    (w : ℕ → Option Bool) (hw : RealizableRow length w) :
    2 * indexIntegerScore kind w length gap ≤ intercept + price * indexHoleCount w length := by
  by_cases hsmall : indexHoleCount w length ≤ cap
  · have hrow := hrows _ hsmall w hw rfl
    have hprice := checkPrice_sound hcheck _ hsmall
    omega
  · have hrow := htail w hw (by omega)
    have hprice := checkPrice_sound hcheck cap le_rfl
    have hmono := Nat.mul_le_mul_left price (by omega : cap ≤ indexHoleCount w length)
    omega

theorem finite_price_bound {kind : ScoreKind} {gap length cap intercept price : ℕ} {upper : ℕ → ℕ}
    (hcheck : checkPrice upper cap intercept price = true)
    (hrows : ∀ holes, holes ≤ cap → BoundForRows kind gap length holes (upper holes))
    (htail : ∀ w, RealizableRow length w → cap < indexHoleCount w length →
      indexIntegerScore kind w length gap ≤ upper cap)
    {w : Row length} {rank : ℕ → ℕ} {cut : ℕ}
    (ha : Admissible (present w) rank) (hp : IsPrefix w rank cut) :
    2 * integerScore kind w gap ≤ intercept + price * holeCount w := by
  have h := price_bound hcheck hrows htail (extend w) (realizableRow_of_prefix ha hp)
  simpa only [← integerScore_eq_indexIntegerScore, ← holeCount_eq_indexHoleCount] using h

theorem single_expectation_price {gap length cap intercept price : ℕ} {upper : ℕ → ℕ}
    (hgap : 0 < gap) (hcheck : checkPrice upper cap intercept price = true)
    (hrows : ∀ holes, holes ≤ cap → BoundForRows .single gap length holes (upper holes))
    (htail : ∀ w, RealizableRow length w → cap < indexHoleCount w length →
      indexIntegerScore .single w length gap ≤ upper cap)
    {w : Row length} {rank : ℕ → ℕ} {cut : ℕ}
    (ha : Admissible (present w) rank) (hp : IsPrefix w rank cut) :
    (𝔼 f : Fin length → Bool, (disagreements (fill w f) gap : ℚ)) ≤
      ((intercept : ℚ) + price * holeCount w) / 4 := by
  have hn := finite_price_bound hcheck hrows htail ha hp
  change 2 * score w gap ≤ intercept + price * holeCount w at hn
  have hq : 2 * (score w gap : ℚ) ≤ (intercept : ℚ) + price * holeCount w := by exact_mod_cast hn
  rw [score_eq_twice_expectation w gap hgap] at hq
  linarith

theorem joint_expectation_price {gap length cap intercept price : ℕ} {upper : ℕ → ℕ}
    (hgap : 0 < gap) (hcheck : checkPrice upper cap intercept price = true)
    (hrows : ∀ holes, holes ≤ cap → BoundForRows .joint gap length holes (upper holes))
    (htail : ∀ w, RealizableRow length w → cap < indexHoleCount w length →
      indexIntegerScore .joint w length gap ≤ upper cap)
    {w : Row length} {rank : ℕ → ℕ} {cut : ℕ}
    (ha : Admissible (present w) rank) (hp : IsPrefix w rank cut) :
    2 * (𝔼 f : Fin length → Bool,
      ((disagreements (fill w f) gap : ℚ) + 2 * disagreements (fill w f) (2 * gap))) ≤
      ((intercept : ℚ) + price * holeCount w) / 4 := by
  have hn := finite_price_bound hcheck hrows htail ha hp
  change 2 * jointScore w gap ≤ intercept + price * holeCount w at hn
  have hq : 2 * (jointScore w gap : ℚ) ≤ (intercept : ℚ) + price * holeCount w := by exact_mod_cast hn
  rw [jointScore_eq_four_expectation w gap hgap] at hq
  linarith

end Erdos197Density.Rows

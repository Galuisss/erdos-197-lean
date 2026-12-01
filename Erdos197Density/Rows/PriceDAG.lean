import Erdos197Density.Rows.PriceCheck

/-! Finite dependency certificates for the prices actually used by the envelopes. -/

namespace Erdos197Density.Rows

inductive PriceRule where
  | base
  | previous (index : ℕ)
  | sliding (width inputPrice : ℕ) (support : ℕ → ℕ)

structure PriceEntry where
  kind : ScoreKind
  stage : ℕ
  gap : ℕ
  length : ℕ
  price : ℕ
  intercept : ℕ
  rule : PriceRule

structure PriceWitness where
  size : ℕ
  entry : ℕ → PriceEntry

def PriceEntry.Valid (entry : PriceEntry) : Prop :=
  IntegerPriceBound entry.kind entry.gap entry.length entry.intercept entry.price

def checkPriceEntry (data : PriceWitness) (rows : RowBoundTable)
    (cap maxGap maxLength index : ℕ) : Bool :=
  let e := data.entry index
  decide (0 < e.gap ∧ e.gap ≤ maxGap ∧ e.length ≤ maxLength) &&
    match e.rule with
    | .base => checkInitialPrice rows unrestrictedBound e.kind e.gap e.length
        (min cap e.length) e.intercept e.price
    | .previous source =>
        let p := data.entry source
        decide (source < index ∧ p.kind = e.kind ∧ p.gap = e.gap ∧ p.length = e.length ∧
          p.intercept ≤ e.intercept ∧ p.price ≤ e.price)
    | .sliding width inputPrice support =>
        let old := fun j => (data.entry (support j)).intercept
        decide (e.kind = .single ∧ 0 < width ∧ e.gap + width ≤ e.length ∧
          inputPrice * (width + e.gap) ≤ e.price * width ∧
          slidingIntercept old width (e.length - e.gap) ≤ e.intercept) &&
        (List.range width).all fun j =>
          let p := data.entry (support (j + 1))
          decide (support (j + 1) < index ∧ p.kind = .single ∧ p.gap = e.gap ∧
            p.length = e.gap + (j + 1) ∧ p.price = inputPrice)

theorem priceDAG_valid (data : PriceWitness) (rows : RowBoundTable)
    (cap maxGap maxLength : ℕ)
    (hrows : ∀ kind q n h, 0 < q → q ≤ maxGap → n ≤ maxLength → h ≤ cap →
      BoundForRows kind q n h (rows kind q n h))
    (hcheck : ∀ i, i < data.size → checkPriceEntry data rows cap maxGap maxLength i = true) :
    ∀ i, i < data.size → (data.entry i).Valid := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hc := Bool.and_eq_true_iff.mp (hcheck i hi)
    obtain ⟨hq, hqmax, hnmax⟩ := of_decide_eq_true hc.1
    generalize he : data.entry i = entry at *
    change IntegerPriceBound entry.kind entry.gap entry.length entry.intercept entry.price
    have hcase := hc.2
    dsimp only [checkPriceEntry] at hcase
    cases hr : entry.rule with
    | base =>
      simp only [hr] at hcase
      apply checkInitialPrice_sound hcase
      · intro holes
        exact unrestricted_boundForRows entry.kind entry.gap entry.length holes hq
      · intro holes hh _
        exact hrows _ _ _ _ hq hqmax hnmax (hh.trans (min_le_left _ _))
    | previous source =>
      simp only [hr] at hcase
      obtain ⟨hsource, hk, hq', hn, hintercept, hprice⟩ := of_decide_eq_true hcase
      have hp := ih source hsource (hsource.trans hi)
      change IntegerPriceBound (data.entry source).kind (data.entry source).gap
        (data.entry source).length (data.entry source).intercept (data.entry source).price at hp
      rw [hk, hq', hn] at hp
      exact integer_price_weaken hp hintercept hprice
    | sliding width inputPrice support =>
      simp only [hr] at hcase
      obtain ⟨hparameters, hsupport⟩ := Bool.and_eq_true_iff.mp hcase
      obtain ⟨hkind, hwidth, hsize, hcharge, hintercept⟩ := of_decide_eq_true hparameters
      have hprevious (j : ℕ) (hj : 0 < j) (hjwidth : j ≤ width) :
          IntegerPriceBound .single entry.gap (entry.gap + j)
            (data.entry (support j)).intercept inputPrice := by
        have hs := of_decide_eq_true (List.all_eq_true.mp hsupport (j - 1)
          (List.mem_range.mpr (by omega)))
        have hj' : j - 1 + 1 = j := by omega
        rw [hj'] at hs
        obtain ⟨hsource, hk, hg, hn, hp⟩ := hs
        have hv := ih (support j) hsource (hsource.trans hi)
        change IntegerPriceBound (data.entry (support j)).kind (data.entry (support j)).gap
          (data.entry (support j)).length (data.entry (support j)).intercept
          (data.entry (support j)).price at hv
        simpa only [hk, hg, hn, hp] using hv
      rw [hkind]
      exact sliding_integer_price_valid (fun j => (data.entry (support j)).intercept)
        hwidth hsize hprevious hcharge hintercept

end Erdos197Density.Rows

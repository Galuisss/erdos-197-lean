import Erdos197Density.NumericInterfaces
import Erdos197Density.ExtremalResidues

namespace Erdos197Density

open Filter Rows
open scoped Topology

/-- A robust finite-row estimate passes to any asymptotic hole budget. -/
theorem SingleDifferenceBound.eventually_pairCount_le {budget upper : ℝ}
    (h : SingleDifferenceBound budget upper) (length : ℕ → ℕ)
    (row : ∀ i, Row (length i)) (hsize : Tendsto length atTop atTop)
    (hrow : ∀ᶠ i in atTop, RealizableRow (length i) (extend (row i)))
    (hholes : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, holeFraction (row i) ≤ budget + δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, normalizedPairCount (row i) 960 ≤ upper + ε := by
  obtain ⟨δ, hδ, M₀, hM₀⟩ := h ε hε
  filter_upwards [hsize.eventually_ge_atTop M₀, hrow, hholes δ hδ] with i hi hr hh
  exact hM₀ _ hi _ hr hh

/-- A forced asymptotic lower count strictly above the row bound is impossible. -/
theorem SingleDifferenceBound.no_cut_sequence {budget upper lower : ℝ}
    (h : SingleDifferenceBound budget upper) (hgap : upper < lower)
    (length : ℕ → ℕ) (row : ∀ i, Row (length i)) (hsize : Tendsto length atTop atTop)
    (hrow : ∀ᶠ i in atTop, RealizableRow (length i) (extend (row i)))
    (hholes : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, holeFraction (row i) ≤ budget + δ)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, lower - ε ≤ normalizedPairCount (row i) 960) : False := by
  have he : 0 < (lower - upper) / 3 := by linarith
  obtain ⟨i, hu, hl⟩ :=
    ((h.eventually_pairCount_le length row hsize hrow hholes he).and (hlower _ he)).exists
  linarith

/-- A strict extremal window bound yields its eventual missing-count inequality. -/
theorem eventually_missingCount_ge_of_sigma_lt {C : ℕ} (hC : 2 ≤ C) {budget : ℝ}
    (hbudget : 0 ≤ budget) (hsigma : sigma C < 1 - budget)
    {S : Set ℕ} (hS : Permutable S) :
    ∀ᶠ N in atTop, budget * ((C - 1 : ℕ) : ℝ) * N ≤ (missingCount S N (C * N) : ℝ) := by
  have hupper : ∀ᶠ N in atTop, windowDensityRatio S C N < 1 - budget :=
    eventually_lt_of_limsup_lt ((hS.upperWindowDensity_le_sigma C).trans_lt hsigma)
      (windowDensityRatio_bddAbove S C)
  filter_upwards [hupper, eventually_ge_atTop 1] with N hNratio hN
  rw [windowDensityRatio_nat S (by omega) hN] at hNratio
  have hden : (0 : ℝ) < (((C - 1) * N + 1 : ℕ) : ℝ) := by positivity
  have hcount := (div_lt_iff₀ hden).mp hNratio
  have hlen : C * N + 1 - max 1 N = (C - 1) * N + 1 := by
    rw [max_eq_right hN]
    have hmul : C * N = (C - 1) * N + N := by
      have hh := Nat.sub_add_cancel (by omega : 1 ≤ C)
      nlinarith
    rw [hmul]
    omega
  have hmissing : (intervalCount S N (C * N) : ℝ) + missingCount S N (C * N) =
      (((C - 1) * N + 1 : ℕ) : ℝ) := by
    exact_mod_cast (hlen ▸ intervalCount_add_missingCount S N (C * N))
  push_cast at hmissing hcount
  nlinarith

theorem explicitWindowStatement_of_sigma_bounds
    (hthree : sigma 3 < 65 / 66) (hfour : sigma 4 < 42 / 43) : ExplicitWindowStatement := by
  intro S hS
  have hthree' := eventually_missingCount_ge_of_sigma_lt (C := 3) (by decide)
    (budget := 1 / 66) (by norm_num) (by linarith) hS
  have hfour' := eventually_missingCount_ge_of_sigma_lt (C := 4) (by decide)
    (budget := 1 / 43) (by norm_num) (by linarith) hS
  filter_upwards [hthree', hfour'] with N hN₃ hN₄
  constructor <;> norm_num at * <;> linarith

/-- Discarding finitely many initial indices turns eventual cut bounds into a cut sequence. -/
theorem RowCutSequence.nonempty_of_eventually {budget lowerBound : ℝ} {q : ℕ}
    (hq : 0 < q) (length : ℕ → ℕ) (row : ∀ i, Row (length i)) (error : ℕ → ℝ)
    (hlength : Tendsto length atTop atTop) (herror : Tendsto error atTop (nhds 0))
    (hfields : ∀ᶠ i in atTop, 0 < length i ∧ RealizableRow (length i) (extend (row i)) ∧
      holeFraction (row i) ≤ budget + error i ∧
        lowerBound - error i ≤ normalizedPairCount (row i) q) :
    Nonempty (RowCutSequence budget lowerBound q) := by
  obtain ⟨start, hstart⟩ := eventually_atTop.mp hfields
  refine ⟨{
    length := fun i => length (i + start)
    row := fun i => row (i + start)
    error := fun i => error (i + start)
    modulus_pos := hq
    length_pos := fun i => (hstart (i + start) (by omega)).1
    length_tendsto := hlength.comp (tendsto_add_atTop_nat start)
    realizable := fun i => (hstart (i + start) (by omega)).2.1
    error_tendsto := herror.comp (tendsto_add_atTop_nat start)
    holes := fun i => (hstart (i + start) (by omega)).2.2.1
    pairs := fun i => (hstart (i + start) (by omega)).2.2.2 }⟩

/-- Arbitrarily long actual cuts with arbitrarily small errors form a cut sequence. -/
theorem RowCutSequence.nonempty_of_arbitrarily_large {budget lowerBound : ℝ} {q : ℕ}
    (hq : 0 < q)
    (hcuts : ∀ ε : ℝ, 0 < ε → ∀ M₀ : ℕ, ∃ M : ℕ, M₀ ≤ M ∧
      ∃ w : Row M, RealizableRow M (extend w) ∧ holeFraction w ≤ budget + ε ∧
        lowerBound - ε ≤ normalizedPairCount w q) :
    Nonempty (RowCutSequence budget lowerBound q) := by
  let e := fun i : ℕ => (1 : ℝ) / (i + 1)
  have he : ∀ i, 0 < e i := by intro i; dsimp [e]; positivity
  have hex := fun i => hcuts (e i) (he i) (i + 1)
  choose length hlength row hrow hholes hpairs using hex
  have heps : Tendsto e atTop (nhds 0) := by
    have ht : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun i => by linarith) tendsto_natCast_atTop_atTop
    exact ht.const_div_atTop 1
  refine ⟨{
    length := length
    row := row
    error := e
    modulus_pos := hq
    length_pos := fun i => lt_of_lt_of_le (Nat.zero_lt_succ i) (hlength i)
    length_tendsto := tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (hlength i)) tendsto_id
    realizable := hrow
    error_tendsto := heps
    holes := hholes
    pairs := hpairs }⟩

/-- Any asymptotic sequence of actual cuts can be thinned to the common record interface. -/
theorem RowCutSequence.nonempty_of_asymptotic {budget lowerBound : ℝ} {q : ℕ}
    (hq : 0 < q) (length : ℕ → ℕ) (row : ∀ i, Row (length i))
    (hlength : Tendsto length atTop atTop)
    (hrow : ∀ᶠ i in atTop, RealizableRow (length i) (extend (row i)))
    (hholes : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, holeFraction (row i) ≤ budget + ε)
    (hpairs : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, lowerBound - ε ≤ normalizedPairCount (row i) q) :
    Nonempty (RowCutSequence budget lowerBound q) := by
  apply RowCutSequence.nonempty_of_arbitrarily_large hq
  intro ε hε M₀
  obtain ⟨i, hlen, hr, hh, hp⟩ := ((hlength.eventually_ge_atTop M₀).and
    (hrow.and ((hholes ε hε).and (hpairs ε hε)))).exists
  exact ⟨length i, hlen, row i, hr, hh, hp⟩

theorem SingleDifferenceBound.lower_le_of_cut_sequence {budget upper lowerBound : ℝ}
    (h : SingleDifferenceBound budget upper) (cuts : RowCutSequence budget lowerBound 960) :
    lowerBound ≤ upper := by
  by_contra hbad
  apply h.no_cut_sequence (lt_of_not_ge hbad) cuts.length cuts.row cuts.length_tendsto
    (Eventually.of_forall cuts.realizable)
  · intro δ hδ
    filter_upwards [(tendsto_order.mp cuts.error_tendsto).2 δ hδ] with i hi
    exact (cuts.holes i).trans (by linarith)
  · intro ε hε
    filter_upwards [(tendsto_order.mp cuts.error_tendsto).2 ε hε] with i hi
    exact (show lowerBound - ε ≤ lowerBound - cuts.error i by linarith).trans (cuts.pairs i)

end Erdos197Density

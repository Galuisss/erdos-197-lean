import Erdos197Density.NumericWindowLimits
import Erdos197Density.NumericFiniteCut
import Erdos197Density.NumericCuts
import Erdos197Density.PairCountFractions

namespace Erdos197Density

open Filter Rows
open scoped Topology
noncomputable section
open Classical

theorem eventually_exists_balanced_numeric_cut {S : ℕ → Set ℕ} {N : ℕ → ℕ}
    {rank : ℕ → ℕ → ℕ} {C q : ℕ} {v budget : ℝ}
    (hC : 3 ≤ C) (hq : 0 < q) (hAd : ∀ i, Admissible (S i) (rank i))
    (hN : Tendsto N atTop atTop)
    (hclasses : ∀ r : Fin q, Tendsto (fun i => windowResidueDensityRatio (S i) C (N i) q r)
      atTop (nhds v))
    (anchor : ℕ → Fin (2 * q) → ℕ)
    (hanchors : ∀ᶠ i in atTop, ∀ s : Fin (2 * q),
      anchor i s ∈ S i ∧ anchor i s % (2 * q) = s.val ∧ anchor i s < N i ∧
        ∀ y, N i ≤ y → y ∈ S i → rank i (anchor i s) < rank i y)
    (hbudget : 1 - v ≤ budget)
    (hmargin : budget < ((C : ℝ) - 2) / (3 * ((C : ℝ) - 1))) :
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∃ cut : ℕ, ∀ r < q,
      let t := ((C : ℝ) - 2) / (3 * ((C : ℝ) - 1)) - budget / 2
      t - η ≤ expectedResidueFraction
        (ofRank (S i) (rank i) cut (N i) 1 (C * N i + 1 - N i)) q r ∧
      expectedResidueFraction (ofRank (S i) (rank i) cut (N i) 1 (C * N i + 1 - N i)) q r ≤
        1 - t + η := by
  intro η hη
  have hlen := window_length_tendsto (by omega : 2 ≤ C) hN
  have hhalf := window_half_length_tendsto hC hN
  have hlenR : Tendsto (fun i => ((C * N i + 1 - N i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hlen
  have hround : ∀ᶠ i in atTop,
      6 * (q : ℝ) / ((C * N i + 1 - N i : ℕ) : ℝ) < η / 4 :=
    (tendsto_order.mp (hlenR.const_div_atTop (6 * (q : ℝ)))).2 _ (by positivity)
  have hu := numeric_cut_mass_tendsto hC hN
  have hulo := (tendsto_order.mp hu).1
    (((C : ℝ) - 2) / (3 * ((C : ℝ) - 1)) - η / 4) (by linarith)
  have huhi := (tendsto_order.mp hu).2
    (((C : ℝ) - 2) / (3 * ((C : ℝ) - 1)) + η / 4) (by linarith)
  have hholes : ∀ᶠ i in atTop, ∀ s : Fin q,
      (intervalResidueCount (S i)ᶜ (N i) (C * N i) q s : ℝ) /
        (intervalResidueCount Positives (N i) (C * N i) q s : ℝ) ≤ budget + η / 2 := by
    apply eventually_all.mpr
    intro s
    exact ((tendsto_order.mp (window_residue_holeFraction_tendsto (by omega : 2 ≤ C) hq hN hclasses s)).2
      (budget + η / 2) (by linarith)).mono (fun _ hi => hi.le)
  have hattain := eventually_numeric_threshold_attainable hC hq hN hclasses (hbudget.trans_lt hmargin)
  filter_upwards [hN.eventually_ge_atTop 1, hlen.eventually_ge_atTop (2 * q), hhalf.eventually_ge_atTop (2 * q),
    hanchors, hholes, hattain, hulo, huhi, hround] with i hi hli hhi hai hholes_i hati hul hui hri
  have hNM : 2 * N i ≤ C * N i := Nat.mul_le_mul_right (N i) (by omega : 2 ≤ C)
  obtain ⟨cut, hc⟩ := exists_numeric_window_cut (hAd i) hi hNM hq hli hhi (anchor i)
    (fun s => (hai s).1) (fun s => (hai s).2.1) (fun s => (hai s).2.2.1)
    (fun s y hy hyS => (hai s).2.2.2 y hy hyS) hholes_i hati
  refine ⟨cut, ?_⟩
  intro r hr
  have hh := hc r hr
  dsimp only at hh ⊢
  constructor <;> linarith [hh.1, hh.2]

/-- A high extremal occupancy produces actual balanced cuts at every fixed modulus. -/
theorem numeric_window_rowCutSequence {C q : ℕ} (hC : 3 ≤ C) (hq : 0 < q)
    {budget : ℝ} (hbudget0 : 0 ≤ budget)
    (hmargin : budget < ((C : ℝ) - 2) / (3 * ((C : ℝ) - 1)))
    (hsigma : 1 - budget ≤ sigma C) :
    let t := ((C : ℝ) - 2) / (3 * ((C : ℝ) - 1)) - budget / 2
    Nonempty (RowCutSequence budget (2 * t * (1 - t)) q) := by
  let u := ((C : ℝ) - 2) / (3 * ((C : ℝ) - 1))
  let t := u - budget / 2
  have hCR : (2 : ℝ) < C := by exact_mod_cast (by omega : 2 < C)
  have hu : 0 < u := by
    dsimp [u]
    exact div_pos (by linarith) (by nlinarith)
  have huupper : u ≤ 1 / 3 := by
    dsimp [u]
    apply (div_le_iff₀ (by nlinarith : 0 < 3 * ((C : ℝ) - 1))).mpr
    nlinarith
  have ht : 0 < t := by dsimp [t]; linarith
  have htop : t ≤ 1 / 2 := by dsimp [t]; linarith
  have hsigmapos : 0 < sigma C := by linarith
  obtain ⟨S, N, rank, anchor, hS, hAd, _, _, hN, hwhole, hfine, _, hanchor⟩ :=
    exists_anchored_extremal_windows C (2 * q) (by omega) (by omega) hsigmapos (fun _ _ _ => True)
      (fun _ _ _ => Eventually.of_forall (fun _ => trivial))
  have hclasses := window_residue_limits_coarsen hq hN hfine
  have hcut := eventually_exists_balanced_numeric_cut hC hq hAd hN hclasses anchor hanchor
    (show 1 - sigma C ≤ budget by linarith) hmargin
  have hlen := window_length_tendsto (by omega : 2 ≤ C) hN
  have hlenR : Tendsto (fun i => ((C * N i + 1 - N i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hlen
  have hholes := Rows.holeFraction_ofRank_window_tendsto (rank := rank) (cut := fun _ => 0) (by omega : 2 ≤ C) hN hwhole
  apply RowCutSequence.nonempty_of_arbitrarily_large hq
  intro ε hε M₀
  let δ := min (t / 2) (min 1 (ε / 16))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδt : δ ≤ t / 2 := min_le_left _ _
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have hholeEvent : ∀ᶠ i in atTop,
      holeFraction (ofRank (S i) (rank i) 0 (N i) 1 (C * N i + 1 - N i)) ≤ budget + ε :=
    ((tendsto_order.mp hholes).2 (budget + ε) (by linarith)).mono (fun _ hi => hi.le)
  have hcEvent : ∀ᶠ i in atTop, (q : ℝ) / (2 * ((C * N i + 1 - N i : ℕ) : ℝ)) < ε / 2 := by
    have hh := hlenR.const_div_atTop ((q : ℝ) / 2)
    have hh' : Tendsto (fun i => (q : ℝ) / (2 * ((C * N i + 1 - N i : ℕ) : ℝ))) atTop (nhds 0) := by
      convert hh using 1
      funext i
      ring
    exact (tendsto_order.mp hh').2 _ (by positivity)
  obtain ⟨i, ⟨cut, hc⟩, hmin, hpos, hNi, hhol, hcor⟩ := ((hcut δ hδ).and
    ((hlen.eventually_ge_atTop M₀).and ((hlen.eventually_gt_atTop 0).and
      ((hN.eventually_ge_atTop 1).and (hholeEvent.and hcEvent))))).exists
  let w := ofRank (S i) (rank i) cut (N i) 1 (C * N i + 1 - N i)
  refine ⟨_, hmin, w, realizableRow_ofRank (hAd i) _ _ _, ?_, ?_⟩
  · have heq : holeFraction w = holeFraction (ofRank (S i) (rank i) 0 (N i) 1 (C * N i + 1 - N i)) := by
      dsimp only [w]
      rw [holeFraction_ofRank_interval _ _ _ _ _ hNi hpos,
        holeFraction_ofRank_interval _ _ _ _ _ hNi hpos]
    exact heq ▸ hhol
  · have hbound := normalizedPairCount_lower w q hq hpos (t - δ) (by linarith) (by linarith)
      (fun r hr => by
        have hh := hc r hr
        change t - δ ≤ expectedResidueFraction w q r ∧ expectedResidueFraction w q r ≤ 1 - t + δ at hh
        constructor
        · exact hh.1
        · linarith [hh.2])
    have hdiff : 2 * t * (1 - t) - ε ≤ 2 * (t - δ) * (1 - (t - δ)) -
        (q : ℝ) / (2 * ((C * N i + 1 - N i : ℕ) : ℝ)) := by
      nlinarith [mul_nonneg hδ.le (show 0 ≤ 1 - δ by linarith), mul_nonneg hδ.le ht.le]
    exact hdiff.trans hbound

theorem sigma_three_lt_of_singleDifferenceBound
    (h : SingleDifferenceBound (1 / 66) (266592 / 1000000)) : sigma 3 < 65 / 66 := by
  by_contra hbad
  have hsigma : 1 - (1 / 66 : ℝ) ≤ sigma 3 := by linarith
  have hc := numeric_window_rowCutSequence (C := 3) (q := 960) (by decide) (by decide)
    (budget := 1 / 66) (by norm_num) (by norm_num) hsigma
  dsimp only at hc
  norm_num at hc
  have hb := h.lower_le_of_cut_sequence (Classical.choice hc)
  norm_num at hb

theorem sigma_four_lt_of_singleDifferenceBound
    (h : SingleDifferenceBound (1 / 43) (332288 / 1000000)) : sigma 4 < 42 / 43 := by
  by_contra hbad
  have hsigma : 1 - (1 / 43 : ℝ) ≤ sigma 4 := by linarith
  have hc := numeric_window_rowCutSequence (C := 4) (q := 960) (by decide) (by decide)
    (budget := 1 / 43) (by norm_num) (by norm_num) hsigma
  dsimp only at hc
  norm_num at hc
  have hb := h.lower_le_of_cut_sequence (Classical.choice hc)
  norm_num at hb

theorem explicitWindowStatement_of_discordance (h : DiscordanceStatement) : ExplicitWindowStatement :=
  explicitWindowStatement_of_sigma_bounds (sigma_three_lt_of_singleDifferenceBound h.1)
    (sigma_four_lt_of_singleDifferenceBound h.2)

end
end Erdos197Density

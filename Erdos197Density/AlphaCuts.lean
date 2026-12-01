import Erdos197Density.AlphaCutLimits
import Erdos197Density.AlphaExtremalData

namespace Erdos197Density

open Filter Rows
open scoped Topology
noncomputable section
open Classical

/-- High initial density supplies the actual alpha-cut rows at every fixed modulus. -/
theorem alpha_rowCutSequence (hwindows : ExplicitWindowStatement) {q : ℕ}
    (hq : 0 < q) (hAlpha : 39 / 41 ≤ alpha) :
    Nonempty (RowCutSequence (2 / 41) (780 / 1681) q) := by
  obtain ⟨S, X, B, rank, anchor, hS, hAd, hB, _, hX, hwhole, hclasses, hbuffer, hanchors, hbudgets⟩ :=
    exists_anchored_alpha_extremal_data hq hwindows hAlpha (fun _ _ _ => True)
      (fun _ _ _ => Eventually.of_forall (fun _ => trivial))
  have hcut := eventually_exists_balanced_alpha_cut hq hAlpha hAd hX
    (fun i => (Nat.succ_le_succ (Nat.zero_le i)).trans (hB i)) hbuffer hclasses anchor hanchors hbudgets
  have hXR : Tendsto (fun i => (X i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hX
  have hholes : Tendsto (fun i => holeFraction (ofRank (S i) (rank i) 0 1 1 (X i)))
      atTop (nhds (1 - alpha)) := by
    apply ((tendsto_const_nhds (x := (1 : ℝ))).sub hwhole).congr'
    filter_upwards [hX.eventually_gt_atTop 0] with i hi
    rw [holeFraction_ofRank_interval _ _ _ _ _ le_rfl hi]
    simp only [Nat.add_sub_cancel_left]
    rfl
  apply RowCutSequence.nonempty_of_arbitrarily_large hq
  intro ε hε M₀
  let t : ℝ := 15 / 41
  let δ := min (t / 2) (min 1 (ε / 16))
  have ht : 0 < t := by norm_num [t]
  have htop : t ≤ 1 / 2 := by norm_num [t]
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδt : δ ≤ t / 2 := min_le_left _ _
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have hholeEvent : ∀ᶠ i in atTop,
      holeFraction (ofRank (S i) (rank i) 0 1 1 (X i)) ≤ 2 / 41 + ε :=
    ((tendsto_order.mp hholes).2 (2 / 41 + ε) (by linarith)).mono (fun _ hi => hi.le)
  have hcEvent : ∀ᶠ i in atTop, (q : ℝ) / (2 * (X i : ℝ)) < ε / 2 := by
    have hh : Tendsto (fun i => (q : ℝ) / (2 * (X i : ℝ))) atTop (nhds 0) := by
      convert hXR.const_div_atTop ((q : ℝ) / 2) using 1
      funext i
      ring
    exact (tendsto_order.mp hh).2 _ (by positivity)
  obtain ⟨i, ⟨cut, hc⟩, hmin, hpos, hhol, hcor⟩ := ((hcut δ hδ).and
    ((hX.eventually_ge_atTop M₀).and ((hX.eventually_gt_atTop 0).and
      (hholeEvent.and hcEvent)))).exists
  let w := ofRank (S i) (rank i) cut 1 1 (X i)
  refine ⟨X i, hmin, w, realizableRow_ofRank (hAd i) _ _ _, ?_, ?_⟩
  · have heq : holeFraction w = holeFraction (ofRank (S i) (rank i) 0 1 1 (X i)) := by
      dsimp only [w]
      rw [holeFraction_ofRank_interval _ _ _ _ _ le_rfl hpos,
        holeFraction_ofRank_interval _ _ _ _ _ le_rfl hpos]
    exact heq ▸ hhol
  · have hbound := normalizedPairCount_lower w q hq hpos (t - δ) (sub_nonneg.mpr (hδt.trans (half_le_self ht.le))) ((sub_le_self t hδ.le).trans htop)
      (fun r hr => by
        have hh := hc r hr
        change t - δ ≤ expectedResidueFraction w q r ∧ expectedResidueFraction w q r ≤ 26 / 41 + δ at hh
        constructor
        · exact hh.1
        · dsimp only [t] at *
          linarith [hh.2])
    have hdiff : 2 * t * (1 - t) - ε ≤
        2 * (t - δ) * (1 - (t - δ)) - (q : ℝ) / (2 * (X i : ℝ)) := by
      nlinarith [mul_nonneg hδ.le (show 0 ≤ 1 - δ by linarith), mul_nonneg hδ.le ht.le]
    have htval : 2 * t * (1 - t) = 780 / 1681 := by norm_num [t]
    rw [htval] at hdiff
    exact hdiff.trans hbound

/-- The explicit windows and the joint numerical oracle imply the alpha upper bound. -/
theorem alpha_le_of_window_and_jointDifferenceBound (hwindows : ExplicitWindowStatement)
    (hjoint : JointDifferenceBound (2 / 41) (463062 / 1000000)) : alpha ≤ 39 / 41 := by
  apply alpha_le_of_jointDifferenceBound_and_cuts hjoint
  intro hAlpha K
  exact alpha_rowCutSequence hwindows (by positivity : 0 < 2 ^ (K + 1) * 960) hAlpha

end
end Erdos197Density

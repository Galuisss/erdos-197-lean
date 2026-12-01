import Erdos197Density.AlphaFiniteCut
import Erdos197Density.InitialResidueLimits

namespace Erdos197Density

open Filter Rows
open scoped Topology
noncomputable section
open Classical

private theorem stopping_mass_upper {visited opportunities weight modulus X : ℕ}
    (h : 41 * visited ≤ weight * opportunities + 40) :
    (modulus : ℝ) * visited / X ≤
      ((weight : ℝ) * ((modulus : ℝ) * opportunities / X) + 40 * (modulus : ℝ) / X) / 41 := by
  have hR : (41 : ℝ) * visited ≤ (weight : ℝ) * opportunities + 40 := by exact_mod_cast h
  have hm := mul_le_mul_of_nonneg_left hR (show 0 ≤ (modulus : ℝ) / X by positivity)
  linear_combination (1 / 41 : ℝ) * hm

private theorem stopping_mass_lower {visited opportunities weight modulus X : ℕ}
    (h : weight * opportunities ≤ 41 * visited) :
    (weight : ℝ) / 41 * ((modulus : ℝ) * opportunities / X) ≤ (modulus : ℝ) * visited / X := by
  have hR : (weight : ℝ) * opportunities ≤ (41 : ℝ) * visited := by exact_mod_cast h
  have hm := mul_le_mul_of_nonneg_left hR (show 0 ≤ (modulus : ℝ) / X by positivity)
  linear_combination (1 / 41 : ℝ) * hm

/-- Initial extremal residue limits and the three companion budgets yield actual balanced cuts. -/
theorem eventually_exists_balanced_alpha_cut {S : ℕ → Set ℕ} {X B : ℕ → ℕ}
    {rank : ℕ → ℕ → ℕ} {q : ℕ} (hq : 0 < q)
    (hAlpha : 39 / 41 ≤ alpha) (hAd : ∀ i, Admissible (S i) (rank i))
    (hX : Tendsto X atTop atTop) (hB : ∀ i, 1 ≤ B i)
    (hbuffer : Tendsto (fun i => (B i : ℝ) / X i) atTop (nhds 0))
    (hclasses : ∀ r : Fin (12 * q),
      Tendsto (fun i => residueDensityRatio (S i) (X i) (12 * q) r) atTop (nhds alpha))
    (anchor : ℕ → Fin (12 * q) → ℕ)
    (hanchors : ∀ᶠ i in atTop, ∀ s : Fin (12 * q), anchor i s ∈ S i ∧
      anchor i s % (12 * q) = s.val ∧ anchor i s < B i ∧
      ∀ y, B i ≤ y → y ∈ S i → rank i (anchor i s) < rank i y)
    (hbudgets : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      (∀ r : Fin q, (q : ℝ) * (intervalResidueCount (S i)ᶜ 1 (X i / 3) q r : ℝ) / X i ≤
        (1 - alpha) - 1 / 99 + η) ∧
      (∀ r : Fin q, (q : ℝ) * (intervalResidueCount (S i)ᶜ (X i / 6) (X i / 4) q r : ℝ) / X i ≤
        5 * (1 - alpha) / 6 - 3 / 172 + η) ∧
      (∀ r : Fin (2 * q), ((2 * q : ℕ) : ℝ) *
        (intervalResidueCount (S i)ᶜ (X i / 3) (X i / 2) (2 * q) r : ℝ) / X i ≤
          2 * (1 - alpha) / 3 + η)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∃ cut : ℕ, ∀ r < q,
      15 / 41 - δ ≤ expectedResidueFraction (ofRank (S i) (rank i) cut 1 1 (X i)) q r ∧
      expectedResidueFraction (ofRank (S i) (rank i) cut 1 1 (X i)) q r ≤ 26 / 41 + δ := by
  intro δ hδ
  let η := δ / 100
  have hη : 0 < η := by dsimp [η]; positivity
  have hηδ : 65 * η ≤ δ := by dsimp [η]; linarith
  have h3q : 0 < 3 * q := by omega
  have h12q : 0 < 12 * q := by omega
  have hclass₃ := initial_residue_limits_of_dvd h3q h12q
    (show 3 * q ∣ 12 * q from ⟨4, by ring⟩) hclasses
  have hclassq := initial_residue_limits_of_dvd hq h12q
    (show q ∣ 12 * q from ⟨12, by ring⟩) hclasses
  have hXR : Tendsto (fun i => (X i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hX
  have hround := hXR.const_div_atTop (q : ℝ)
  have hround₃ := hXR.const_div_atTop ((3 * q : ℕ) : ℝ)
  have hwidthLim : Tendsto (fun i => (100 : ℝ) * q * (B i + 1) / X i) atTop (nhds 0) := by
    have hh := (hbuffer.add (hXR.const_div_atTop (1 : ℝ))).const_mul (100 * (q : ℝ))
    simp only [add_zero, mul_zero] at hh
    convert hh using 1
    funext i
    ring
  have hwidth := ((tendsto_order.mp hwidthLim).2 η hη).mono (fun _ hi => hi.le)
  have hroundEvent := ((tendsto_order.mp hround).2 η hη).mono (fun _ hi => hi.le)
  have hholes : ∀ᶠ i in atTop, ∀ r : Fin q,
      (q : ℝ) * (intervalResidueCount (S i)ᶜ 1 (X i) q r : ℝ) / X i ≤ 2 / 41 + η := by
    apply eventually_all.mpr
    intro r
    have hh := initial_residue_holeMass_tendsto hX hq r.isLt (hclassq r)
    exact ((tendsto_order.mp hh).2 (2 / 41 + η) (by linarith)).mono (fun _ hi => hi.le)
  have hgeom : ∀ᶠ i in atTop, ∀ r : Fin (3 * q),
      0 < intervalResidueCount Positives 1 (X i / 2) (3 * q) r ∧
      (((16 : ℝ) * (((3 * q : ℕ) : ℝ) *
        (intervalResidueCount Positives 1 (X i / 2) (3 * q) r : ℝ) / X i) +
          40 * ((3 * q : ℕ) : ℝ) / X i) / 41 ≤ 8 / 41 + η) ∧
      (8 / 41 - η ≤ (16 : ℝ) / 41 * (((3 * q : ℕ) : ℝ) *
        (intervalResidueCount Positives 1 (X i / 2) (3 * q) r : ℝ) / X i)) ∧
      (((25 : ℝ) * (((3 * q : ℕ) : ℝ) *
        (intervalResidueCount Positives 1 (X i) (3 * q) r : ℝ) / X i) +
          40 * ((3 * q : ℕ) : ℝ) / X i) / 41 ≤ 25 / 41 + η) ∧
      (25 / 41 - η ≤ (25 : ℝ) / 41 * (((3 * q : ℕ) : ℝ) *
        (intervalResidueCount Positives 1 (X i) (3 * q) r : ℝ) / X i)) ∧
      (((3 * q : ℕ) : ℝ) * (intervalResidueCount Positives ((3 * X i) / 4 + 1) (X i) (3 * q) r : ℝ) /
        X i ≤ 1 / 4 + η) := by
    apply eventually_all.mpr
    intro r
    have hhalf := initial_opportunity_div_scaled_tendsto hX (p := 2) (by decide) h3q r.isLt
    have hfull := initial_opportunity_div_scaled_tendsto hX (p := 1) (by decide) h3q r.isLt
    simp only [Nat.div_one, Nat.cast_one, div_one] at hfull
    have hhalfUpper := ((hhalf.const_mul 16).add (hround₃.const_mul 40)).div_const 41
    have hfullUpper := ((hfull.const_mul 25).add (hround₃.const_mul 40)).div_const 41
    have hhalfLower := hhalf.const_mul ((16 : ℝ) / 41)
    have hfullLower := hfull.const_mul ((25 : ℝ) / 41)
    norm_num at hhalfUpper hfullUpper hhalfLower hfullLower
    have hp := (tendsto_order.mp hhalf).1 0 (by norm_num)
    have hu := ((tendsto_order.mp hhalfUpper).2 (8 / 41 + η) (by linarith)).mono (fun _ hi => hi.le)
    have hl := ((tendsto_order.mp hhalfLower).1 (8 / 41 - η) (by linarith)).mono (fun _ hi => hi.le)
    have hfu := ((tendsto_order.mp hfullUpper).2 (25 / 41 + η) (by linarith)).mono (fun _ hi => hi.le)
    have hfl := ((tendsto_order.mp hfullLower).1 (25 / 41 - η) (by linarith)).mono (fun _ hi => hi.le)
    have hqtr := ((tendsto_order.mp (initial_last_quarter_opportunity_scaled_tendsto hX h3q r.isLt)).2
      (1 / 4 + η) (by linarith)).mono (fun _ hi => hi.le)
    filter_upwards [hp, hu, hl, hfu, hfl, hqtr] with i hpi hui hli hfui hfli hqi
    refine ⟨?_, ?_, ?_, ?_, ?_, hqi⟩
    rotate_left
    · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hui
    · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hli
    · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hfui
    · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hfli
    by_contra hzero
    have hz : intervalResidueCount Positives 1 (X i / 2) (3 * q) r = 0 := by omega
    simp only [hz, Nat.cast_zero, mul_zero, zero_div] at hpi
    exact (lt_irrefl 0) hpi
  have hattain : ∀ᶠ i in atTop, ∃ r : Fin (3 * q),
      25 * intervalResidueCount Positives 1 (X i) (3 * q) r ≤
        41 * intervalResidueCount (S i) 1 (X i) (3 * q) r := by
    let r : Fin (3 * q) := ⟨0, h3q⟩
    have hfull := initial_opportunity_div_scaled_tendsto hX (p := 1) (by decide) h3q r.isLt
    simp only [Nat.div_one, Nat.cast_one, div_one] at hfull
    have hd := ((hclass₃ r).const_mul 41).sub (hfull.const_mul 25)
    have hp := (tendsto_order.mp hd).1 0 (by linarith)
    filter_upwards [hp, hX.eventually_gt_atTop 0] with i hi hXi
    refine ⟨r, ?_⟩
    change 0 < 41 * (((3 * q : ℕ) : ℝ) *
      (intervalResidueCount (S i) 1 (X i) (3 * q) r : ℝ) / X i) -
      25 * (((3 * q : ℕ) : ℝ) * (intervalResidueCount Positives 1 (X i) (3 * q) r : ℝ) / X i) at hi
    have hm : (25 : ℝ) * (intervalResidueCount Positives 1 (X i) (3 * q) r : ℝ) <
        41 * (intervalResidueCount (S i) 1 (X i) (3 * q) r : ℝ) := by
      have hfac : (0 : ℝ) < ((3 * q : ℕ) : ℝ) / X i := by positivity
      have heq : 41 * (((3 * q : ℕ) : ℝ) *
          (intervalResidueCount (S i) 1 (X i) (3 * q) r : ℝ) / X i) -
          25 * (((3 * q : ℕ) : ℝ) * (intervalResidueCount Positives 1 (X i) (3 * q) r : ℝ) / X i) =
          (((3 * q : ℕ) : ℝ) / X i) *
          (41 * (intervalResidueCount (S i) 1 (X i) (3 * q) r : ℝ) -
            25 * (intervalResidueCount Positives 1 (X i) (3 * q) r : ℝ)) := by ring
      rw [heq] at hi
      exact sub_pos.mp (pos_of_mul_pos_right hi hfac.le)
    exact_mod_cast hm.le
  filter_upwards [hX.eventually_gt_atTop 0, hanchors, hgeom, hattain,
    hwidth, hroundEvent, hholes, hbudgets η hη] with i hXi hai hgi hati hwi hri hhi hbi
  obtain ⟨cut, hhalfStop, hfullStop, hwinner⟩ := exists_alpha_dual_cut (hAd i) (fun r => (hgi r).1) hati
  have hhalfUpper : ∀ r : Fin (3 * q), ((3 * q : ℕ) : ℝ) *
      (intervalResidueCount (rankPrefix (S i) (rank i) cut) 1 (X i / 2) (3 * q) r : ℝ) / X i ≤ 8 / 41 + η := by
    intro r
    exact (stopping_mass_upper (modulus := 3 * q) (X := X i) (hhalfStop r)).trans (hgi r).2.1
  have hfullUpper : ∀ r : Fin (3 * q), ((3 * q : ℕ) : ℝ) *
      (intervalResidueCount (rankPrefix (S i) (rank i) cut) 1 (X i) (3 * q) r : ℝ) / X i ≤ 25 / 41 + η := by
    intro r
    exact (stopping_mass_upper (modulus := 3 * q) (X := X i) (hfullStop r)).trans (hgi r).2.2.2.1
  have hwin : (∃ r : Fin (3 * q), 8 / 41 - η ≤ ((3 * q : ℕ) : ℝ) *
      (intervalResidueCount (rankPrefix (S i) (rank i) cut) 1 (X i / 2) (3 * q) r : ℝ) / X i) ∨
      (∃ r : Fin (3 * q), 25 / 41 - η ≤ ((3 * q : ℕ) : ℝ) *
      (intervalResidueCount (rankPrefix (S i) (rank i) cut) 1 (X i) (3 * q) r : ℝ) / X i) := by
    rcases hwinner with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact Or.inl ⟨r, (hgi r).2.2.1.trans (stopping_mass_lower (modulus := 3 * q) (X := X i) hr)⟩
    · exact Or.inr ⟨r, (hgi r).2.2.2.2.1.trans (stopping_mass_lower (modulus := 3 * q) (X := X i) hr)⟩
  rw [Nat.mul_comm 3 q] at hfullUpper
  have hcoarse := residue_mass_coarsen_upper (rankPrefix (S i) (rank i) cut)
    (a := 1) (b := X i) le_rfl hq (by decide : 0 < 3) (X i) hfullUpper
  have hlower := (hAd i).alpha_cut_marked_or_missing_lower hq (hB i) hη.le
    (show 1 - alpha ≤ 2 / 41 by linarith) (anchor i)
    (fun s => (hai s).1) (fun s => (hai s).2.1) (fun s => (hai s).2.2.1)
    (fun s y hy hyS => (hai s).2.2.2 y hy hyS) hwi hhalfUpper
    (fun r => (hgi r).2.2.2.2.2) hwin hbi.1 hbi.2.1 hbi.2.2
  refine ⟨cut, fun r hr => ?_⟩
  have hb := Rows.alpha_expectedResidueFraction_bounds hXi hq hη.le hri hcoarse hlower hhi r hr
  constructor <;> linarith [hb.1, hb.2]

end
end Erdos197Density

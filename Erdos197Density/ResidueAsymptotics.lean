import Erdos197Density.IntervalRows
import Erdos197Density.PairCounts

namespace Erdos197Density

open Filter Rows
open scoped Topology
noncomputable section
open Classical

theorem tendsto_finite_select {ι : Type*} [Finite ι] {f : ℕ → ι → ℝ} {v : ℝ}
    (h : ∀ r, Tendsto (fun i => f i r) atTop (nhds v)) (r : ℕ → ι) :
    Tendsto (fun i => f i (r i)) atTop (nhds v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ i in atTop, ∀ s : ι, dist (f i s) v < ε :=
    eventually_all.mpr (fun s => (Metric.tendsto_nhds.mp (h s)) ε hε)
  exact he.mono (fun i hi => hi (r i))

theorem intervalResidueCount_congr_mod (S : Set ℕ) (a b q : ℕ) {r s : ℕ}
    (h : r % q = s % q) : intervalResidueCount S a b q r = intervalResidueCount S a b q s := by
  have heq : {n ∈ S | n % q = r % q} = {n ∈ S | n % q = s % q} := by
    ext n
    simp only [Set.mem_ofPred_eq, h]
  exact congrArg (fun T : Set ℕ => intervalCount T a b) heq

/-- Every absolute residue class is the translate of a unique row residue class. -/
theorem exists_residue_shift (base : ℕ) {q r : ℕ} (hq : 0 < q) (hr : r < q) :
    ∃ s : Fin q, (base + s.val) % q = r := by
  letI : NeZero q := ⟨hq.ne'⟩
  let z : ZMod q := (r : ZMod q) - (base : ZMod q)
  let s : Fin q := ⟨z.val, ZMod.val_lt z⟩
  refine ⟨s, ?_⟩
  have hh : ((base + s.val : ℕ) : ZMod q) = (r : ZMod q) := by
    rw [Nat.cast_add]
    change (base : ZMod q) + (z.val : ZMod q) = r
    rw [ZMod.natCast_zmod_val]
    dsimp only [z]
    ring
  have hv := congrArg ZMod.val hh
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hr] using hv

/-- Each residue class has at most one opportunity of rounding error. -/
theorem Rows.opportunityCount_error {n q r : ℕ} (hq : 0 < q) (hr : r < q) :
    |(q : ℝ) * (opportunityCount n q r : ℝ) - n| ≤ q := by
  have hb : n ≤ q * opportunityCount n q r + q ∧ q * opportunityCount n q r ≤ n + q := by
    rw [Rows.opportunityCount_eq n q r hq hr]
    by_cases hrn : r < n
    · simp only [hrn, ite_true, Nat.mul_add, Nat.mul_one]
      have hh := Nat.div_add_mod (n - 1 - r) q
      have hm := Nat.mod_lt (n - 1 - r) hq
      omega
    · simp only [hrn, ite_false, Nat.mul_zero, Nat.zero_add]
      omega
  have hl : (n : ℝ) ≤ (q : ℝ) * opportunityCount n q r + q := by exact_mod_cast hb.1
  have hu : (q : ℝ) * opportunityCount n q r ≤ n + q := by exact_mod_cast hb.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem intervalResidueCount_positives_error {a b q r : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hq : 0 < q) (hr : r < q) :
    |(q : ℝ) * (intervalResidueCount Positives a b q r : ℝ) - (b + 1 - a : ℕ)| ≤ q := by
  obtain ⟨s, hs⟩ := exists_residue_shift a hq hr
  have hh := Rows.opportunityCount_interval a (b + 1 - a) q s ha s.isLt
  have hend : a + (b + 1 - a) - 1 = b := by omega
  rw [hend] at hh
  have hmod : (a + s.val) % q = r % q := by simpa only [Nat.mod_eq_of_lt hr] using hs
  rw [intervalResidueCount_congr_mod Positives a b q hmod] at hh
  rw [← hh]
  exact Rows.opportunityCount_error hq s.isLt

/-- Normalized opportunity counts tend uniformly to one on growing intervals. -/
theorem interval_opportunity_ratio_tendsto {a b r : ℕ → ℕ} {q : ℕ} (hq : 0 < q)
    (hr : ∀ i, r i < q) (ha : ∀ᶠ i in atTop, 1 ≤ a i)
    (hab : ∀ᶠ i in atTop, a i ≤ b i)
    (hlength : Tendsto (fun i => b i + 1 - a i) atTop atTop) :
    Tendsto (fun i => (q : ℝ) * (intervalResidueCount Positives (a i) (b i) q (r i) : ℝ) /
      ((b i + 1 - a i : ℕ) : ℝ)) atTop (nhds 1) := by
  have hlarge : Tendsto (fun i => ((b i + 1 - a i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hlength
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ (hlarge.const_div_atTop (q : ℝ))
  filter_upwards [ha, hab, hlength.eventually_gt_atTop 0] with i hai habi hlen
  have hpos : (0 : ℝ) < ((b i + 1 - a i : ℕ) : ℝ) := by exact_mod_cast hlen
  have heq : (q : ℝ) * (intervalResidueCount Positives (a i) (b i) q (r i) : ℝ) /
      ((b i + 1 - a i : ℕ) : ℝ) - 1 =
      ((q : ℝ) * (intervalResidueCount Positives (a i) (b i) q (r i) : ℝ) -
        ((b i + 1 - a i : ℕ) : ℝ)) / ((b i + 1 - a i : ℕ) : ℝ) := by field_simp
  rw [heq, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (intervalResidueCount_positives_error hai habi hq (hr i)) hpos.le

theorem intervalResidueCount_eq_filter (S : Set ℕ) [DecidablePred (· ∈ S)] {a b q r : ℕ}
    (ha : 1 ≤ a) (hr : r < q) :
    intervalResidueCount S a b q r =
      (((Finset.Icc a b).filter (fun n => n % q = r)).filter (· ∈ S)).card := by
  unfold intervalResidueCount intervalCount
  rw [max_eq_right ha]
  congr 1
  ext n
  simp only [Finset.mem_filter, Set.mem_ofPred_eq, Nat.mod_eq_of_lt hr]
  tauto

theorem intervalResidueCount_positives_eq_filter {a b q r : ℕ}
    (ha : 1 ≤ a) (hr : r < q) :
    intervalResidueCount Positives a b q r =
      ((Finset.Icc a b).filter (fun n => n % q = r)).card := by
  rw [intervalResidueCount_eq_filter Positives ha hr]
  congr 1
  apply Finset.filter_eq_self.mpr
  intro n hn
  have hna := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  exact ha.trans hna

theorem intervalResidueCount_add_compl (S : Set ℕ) {a b q r : ℕ}
    (ha : 1 ≤ a) (hr : r < q) :
    intervalResidueCount S a b q r + intervalResidueCount Sᶜ a b q r =
      intervalResidueCount Positives a b q r := by
  rw [intervalResidueCount_eq_filter S ha hr, intervalResidueCount_eq_filter Sᶜ ha hr,
    intervalResidueCount_positives_eq_filter ha hr]
  have heq : (((Finset.Icc a b).filter (fun n => n % q = r)).filter (· ∈ Sᶜ)) =
      (((Finset.Icc a b).filter (fun n => n % q = r)).filter (· ∉ S)) := by
    ext n
    simp only [Finset.mem_filter, Set.mem_compl_iff]
  rw [heq]
  exact Finset.card_filter_add_card_filter_not _

/-- Fairly normalized occupied counts determine the true missing fraction in each residue. -/
theorem interval_missing_fraction_tendsto {S : ℕ → Set ℕ} {a b r : ℕ → ℕ}
    {q : ℕ} {v : ℝ} (hq : 0 < q) (hr : ∀ i, r i < q)
    (ha : ∀ᶠ i in atTop, 1 ≤ a i) (hab : ∀ᶠ i in atTop, a i ≤ b i)
    (hlength : Tendsto (fun i => b i + 1 - a i) atTop atTop)
    (hpresent : Tendsto (fun i => (q : ℝ) * (intervalResidueCount (S i) (a i) (b i) q (r i) : ℝ) /
      ((b i + 1 - a i : ℕ) : ℝ)) atTop (nhds v)) :
    Tendsto (fun i => (intervalResidueCount (S i)ᶜ (a i) (b i) q (r i) : ℝ) /
      (intervalResidueCount Positives (a i) (b i) q (r i) : ℝ)) atTop (nhds (1 - v)) := by
  have hop := interval_opportunity_ratio_tendsto hq hr ha hab hlength
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (hpresent.div hop (by norm_num : (1 : ℝ) ≠ 0))
  simp only [div_one] at hlim
  apply hlim.congr'
  have hpositive := (tendsto_order.mp hop).1 0 (by norm_num : (0 : ℝ) < 1)
  filter_upwards [ha, hpositive, hlength.eventually_gt_atTop 0] with i hai hpi hLi
  have hL : (((b i + 1 - a i : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast hLi.ne'
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hO : intervalResidueCount Positives (a i) (b i) q (r i) ≠ 0 := by
    intro hz
    simp only [hz, Nat.cast_zero, mul_zero, zero_div] at hpi
    exact (lt_irrefl 0) hpi
  have hOR : (intervalResidueCount Positives (a i) (b i) q (r i) : ℝ) ≠ 0 := by exact_mod_cast hO
  have hsum : (intervalResidueCount (S i) (a i) (b i) q (r i) : ℝ) +
      intervalResidueCount (S i)ᶜ (a i) (b i) q (r i) =
        intervalResidueCount Positives (a i) (b i) q (r i) := by
    exact_mod_cast intervalResidueCount_add_compl (S i) hai (hr i)
  simp only [Pi.div_apply]
  field_simp
  nlinarith

/-- Every fixed residue trace inherits the upper-density obstruction with its own opportunities. -/
theorem Permutable.eventually_residue_holeFraction_ge {S : Set ℕ} (hS : Permutable S)
    {q r : ℕ} (hq : 0 < q) (hr : r < q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, 1 - alpha - ε ≤
      (intervalResidueCount Sᶜ 1 X q r : ℝ) / (intervalResidueCount Positives 1 X q r : ℝ) := by
  have hop : Tendsto (fun X : ℕ => (q : ℝ) * (intervalResidueCount Positives 1 X q r : ℝ) / X)
      atTop (nhds 1) := by
    have hh := interval_opportunity_ratio_tendsto (a := fun _ : ℕ => 1) (b := fun X : ℕ => X)
      (r := fun _ : ℕ => r) hq (fun _ => hr) (Eventually.of_forall (fun _ => le_rfl))
      (eventually_ge_atTop 1) (tendsto_atTop_atTop.mpr (fun M => ⟨M, fun X hX => by omega⟩))
    simpa only [Nat.add_sub_cancel] using hh
  have hquot := (tendsto_const_nhds (x := alpha + ε / 2)).div hop (by norm_num : (1 : ℝ) ≠ 0)
  simp only [div_one] at hquot
  have hqUpper := (tendsto_order.mp hquot).2 (alpha + ε) (by linarith)
  have hpresent := hS.eventually_residueDensityRatio_lt_alpha hq hr (show 0 < ε / 2 by positivity)
  have hopPositive := (tendsto_order.mp hop).1 0 (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hqUpper, hpresent, hopPositive, eventually_ge_atTop 1] with X hUX hPX hOX hX
  have hXR : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hO : intervalResidueCount Positives 1 X q r ≠ 0 := by
    intro hz
    simp only [hz, Nat.cast_zero, mul_zero, zero_div] at hOX
    exact (lt_irrefl 0) hOX
  have hOR : (intervalResidueCount Positives 1 X q r : ℝ) ≠ 0 := by exact_mod_cast hO
  have hscaled := div_le_div_of_nonneg_right hPX.le hOX.le
  have hratio : residueDensityRatio S X q r /
      ((q : ℝ) * (intervalResidueCount Positives 1 X q r : ℝ) / X) =
      (residueCount S X q r : ℝ) / (intervalResidueCount Positives 1 X q r : ℝ) := by
    unfold residueDensityRatio
    field_simp
  rw [hratio] at hscaled
  have hoccupied := hscaled.trans_lt hUX
  have hsum : (residueCount S X q r : ℝ) + intervalResidueCount Sᶜ 1 X q r =
      intervalResidueCount Positives 1 X q r := by
    exact_mod_cast intervalResidueCount_add_compl S (a := 1) (b := X) le_rfl hr
  have hmissing : (intervalResidueCount Sᶜ 1 X q r : ℝ) / (intervalResidueCount Positives 1 X q r : ℝ) =
      1 - (residueCount S X q r : ℝ) / (intervalResidueCount Positives 1 X q r : ℝ) := by
    field_simp
    linarith
  rw [hmissing]
  linarith

theorem Permutable.eventually_residue_holeFraction_ge_two_div_fortyOne {S : Set ℕ}
    (hS : Permutable S) (halpha : alpha ≤ 39 / 41) {q r : ℕ}
    (hq : 0 < q) (hr : r < q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, (2 / 41 : ℝ) - ε ≤
      (intervalResidueCount Sᶜ 1 X q r : ℝ) / (intervalResidueCount Positives 1 X q r : ℝ) := by
  filter_upwards [hS.eventually_residue_holeFraction_ge hq hr hε] with X hX
  linarith

end
end Erdos197Density

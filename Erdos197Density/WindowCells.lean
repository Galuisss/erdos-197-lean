import Erdos197Density.WindowProfile

/-! Integrals of the residue-profile cells. -/

namespace Erdos197Density

open MeasureTheory

theorem floor_scaled_eq_iff {N q k : ℕ} {t : ℝ}
    (hN : 0 < N) (hq : 0 < q) (ht : 0 ≤ t) :
    ⌊(N : ℝ) * t / q⌋₊ = k ↔
      (q : ℝ) * k / N ≤ t ∧ t < (q : ℝ) * ((k : ℝ) + 1) / N := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · intro h
    constructor
    · apply (div_le_iff₀ hNR).mpr
      have := (le_div_iff₀ hqR).mp h.1
      nlinarith
    · apply (lt_div_iff₀ hNR).mpr
      have := (div_lt_iff₀ hqR).mp h.2
      nlinarith
  · intro h
    constructor
    · apply (le_div_iff₀ hqR).mpr
      have := (div_le_iff₀ hNR).mp h.1
      nlinarith
    · apply (div_lt_iff₀ hqR).mpr
      have := (lt_div_iff₀ hNR).mp h.2
      nlinarith

theorem AnchoredWindow.residueProfile_on_cell {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) {q r k : ℕ} (hq : 0 < q) {t : ℝ}
    (ht : t ∈ Set.Ico ((q : ℝ) * k / w.scale)
      ((q : ℝ) * ((k : ℝ) + 1) / w.scale)) :
    w.residueProfile q r t = w.mark (q * k + r) := by
  have hN : 0 < w.scale := by have := w.scale_lower; omega
  have htpos : 0 ≤ t := le_trans (by positivity) ht.1
  have hfloor := (floor_scaled_eq_iff hN hq htpos).mpr ht
  simp only [residueProfile, hfloor]

theorem AnchoredWindow.residueProfile_integral_cell {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) {q : ℕ} (hq : 0 < q) (r k : ℕ) :
    (∫ t in Set.Ico ((q : ℝ) * k / w.scale)
      ((q : ℝ) * ((k : ℝ) + 1) / w.scale), w.residueProfile q r t) =
        ((q : ℝ) / w.scale) * w.mark (q * k + r) := by
  have hN : (0 : ℝ) < w.scale := by
    exact_mod_cast (show 0 < w.scale from by have := w.scale_lower; omega)
  have hab : (q : ℝ) * k / w.scale ≤ (q : ℝ) * ((k : ℝ) + 1) / w.scale := by
    apply div_le_div_of_nonneg_right _ hN.le
    nlinarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg q]
  calc
    _ = ∫ _ in Set.Ico ((q : ℝ) * k / w.scale)
        ((q : ℝ) * ((k : ℝ) + 1) / w.scale), w.mark (q * k + r) :=
      setIntegral_congr_fun measurableSet_Ico (fun _ ht => w.residueProfile_on_cell hq ht)
    _ = _ := by
      simp only [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
        Real.volume_real_Ico_of_le hab, smul_eq_mul]
      ring

theorem AnchoredWindow.residueProfile_integrableOn {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) (q r : ℕ) (a b : ℝ) :
    IntegrableOn (w.residueProfile q r) (Set.Ico a b) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ico a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ico_lt_top.ne
  apply Integrable.of_bound (w.residueProfile_measurable q r).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun t => by
    have ht := w.residueProfile_unit q r t
    simpa only [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2)

/-- Integrating a consecutive block of residue cells gives its exact discrete sum. -/
theorem AnchoredWindow.residueProfile_integral_cells {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) {q : ℕ} (hq : 0 < q) (r a u : ℕ) :
    (∫ t in Set.Ico ((q : ℝ) * a / w.scale)
      ((q : ℝ) * (a + u : ℕ) / w.scale), w.residueProfile q r t) =
        ((q : ℝ) / w.scale) * ∑ k ∈ Finset.Ico a (a + u), w.mark (q * k + r) := by
  have hN : (0 : ℝ) < w.scale := by
    exact_mod_cast (show 0 < w.scale from by have := w.scale_lower; omega)
  induction u with
  | zero => simp
  | succ u ih =>
    have hab : (q : ℝ) * a / w.scale ≤ (q : ℝ) * (a + u : ℕ) / w.scale := by
      gcongr
      omega
    have hbc : (q : ℝ) * (a + u : ℕ) / w.scale ≤
        (q : ℝ) * (a + (u + 1) : ℕ) / w.scale := by
      gcongr
      omega
    have hdis : Disjoint
        (Set.Ico ((q : ℝ) * a / w.scale) ((q : ℝ) * (a + u : ℕ) / w.scale))
        (Set.Ico ((q : ℝ) * (a + u : ℕ) / w.scale)
          ((q : ℝ) * (a + (u + 1) : ℕ) / w.scale)) := by
      apply Set.disjoint_left.mpr
      intro t ht₁ ht₂
      exact not_le_of_gt ht₁.2 ht₂.1
    rw [← Set.Ico_union_Ico_eq_Ico hab hbc,
      setIntegral_union hdis measurableSet_Ico (w.residueProfile_integrableOn q r _ _)
        (w.residueProfile_integrableOn q r _ _), ih]
    have hc := w.residueProfile_integral_cell hq r (a + u)
    have hend : (a + (u + 1) : ℕ) = a + u + 1 := by omega
    rw [hend]
    simpa only [Nat.cast_add, Nat.cast_one, Finset.sum_Ico_succ_top (by omega : a ≤ a + u),
      mul_add] using congrArg (((q : ℝ) / w.scale) *
        (∑ k ∈ Finset.Ico a (a + u), w.mark (q * k + r)) + ·) hc

theorem AnchoredWindow.residueProfile_intervalIntegrable {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) (q r : ℕ) (a b : ℝ) :
    IntervalIntegrable (w.residueProfile q r) volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ico_of_le hab).mpr
      (w.residueProfile_integrableOn q r a b)
  · exact ((intervalIntegrable_iff_integrableOn_Ico_of_le hba).mpr
      (w.residueProfile_integrableOn q r b a)).symm

/-- Moving the two endpoints to the left grid endpoints costs at most two cells. -/
theorem AnchoredWindow.residueProfile_integral_grid_error {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) {q : ℕ} (hq : 0 < q) (r : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    |(∫ t in Set.Ico a b, w.residueProfile q r t) -
      ((q : ℝ) / w.scale) *
        ∑ k ∈ Finset.Ico ⌊(w.scale : ℝ) * a / q⌋₊ ⌊(w.scale : ℝ) * b / q⌋₊,
          w.mark (q * k + r)| ≤ 2 * ((q : ℝ) / w.scale) := by
  let A := ⌊(w.scale : ℝ) * a / q⌋₊
  let B := ⌊(w.scale : ℝ) * b / q⌋₊
  let a₀ := (q : ℝ) * A / w.scale
  let b₀ := (q : ℝ) * B / w.scale
  have hN : 0 < w.scale := by have := w.scale_lower; omega
  have hNR : (0 : ℝ) < w.scale := by exact_mod_cast hN
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hAB : A ≤ B := Nat.floor_mono (by gcongr)
  have hab₀ : a₀ ≤ b₀ := by dsimp [a₀, b₀]; gcongr
  have hacell := (floor_scaled_eq_iff hN hq ha).mp (show ⌊(w.scale : ℝ) * a / q⌋₊ = A from rfl)
  have hbcell := (floor_scaled_eq_iff hN hq (ha.trans hab)).mp
    (show ⌊(w.scale : ℝ) * b / q⌋₊ = B from rfl)
  have haerr : |a₀ - a| ≤ (q : ℝ) / w.scale := by
    rw [abs_of_nonpos (by exact sub_nonpos.mpr hacell.1)]
    have he : (q : ℝ) * ((A : ℝ) + 1) / w.scale = a₀ + (q : ℝ) / w.scale := by dsimp [a₀]; ring
    linarith [hacell.2]
  have hberr : |b₀ - b| ≤ (q : ℝ) / w.scale := by
    rw [abs_of_nonpos (by exact sub_nonpos.mpr hbcell.1)]
    have he : (q : ℝ) * ((B : ℝ) + 1) / w.scale = b₀ + (q : ℝ) / w.scale := by dsimp [b₀]; ring
    linarith [hbcell.2]
  have hnorm : ∀ t : ℝ, ‖w.residueProfile q r t‖ ≤ 1 := fun t => by
    have ht := w.residueProfile_unit q r t
    simpa only [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
  have hIa : |∫ t in a..a₀, w.residueProfile q r t| ≤ |a₀ - a| := by
    simpa only [Real.norm_eq_abs, one_mul] using
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hnorm t)
  have hIb : |∫ t in b..b₀, w.residueProfile q r t| ≤ |b₀ - b| := by
    simpa only [Real.norm_eq_abs, one_mul] using
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hnorm t)
  have hgrid : (∫ t in Set.Ico a₀ b₀, w.residueProfile q r t) =
      ((q : ℝ) / w.scale) * ∑ k ∈ Finset.Ico A B, w.mark (q * k + r) := by
    simpa only [Nat.add_sub_of_le hAB] using w.residueProfile_integral_cells hq r A (B - A)
  change |(∫ t in Set.Ico a b, w.residueProfile q r t) -
    ((q : ℝ) / w.scale) * ∑ k ∈ Finset.Ico A B, w.mark (q * k + r)| ≤ _
  rw [← hgrid, integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab₀,
    intervalIntegral.integral_interval_sub_interval_comm
      (w.residueProfile_intervalIntegrable q r a b)
      (w.residueProfile_intervalIntegrable q r a₀ b₀)
      (w.residueProfile_intervalIntegrable q r a a₀)]
  calc
    _ ≤ |∫ t in a..a₀, w.residueProfile q r t| +
        |∫ t in b..b₀, w.residueProfile q r t| := abs_sub _ _
    _ ≤ |a₀ - a| + |b₀ - b| := add_le_add hIa hIb
    _ ≤ 2 * ((q : ℝ) / w.scale) := by linarith

end Erdos197Density

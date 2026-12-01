import Erdos197Density.CertificateCheck.ProfileBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Erdos197Density.Certificates

open MeasureTheory

/-- The dyadic prefix is integrable on each finite certificate cell. -/
theorem dyadicPrefix_intervalIntegrable {f : ℝ → ℝ} (hmeas : Measurable f)
    (hunit : ∀ t, 0 ≤ f t ∧ f t ≤ 1) (levels : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun s => ∑ level ∈ Finset.range levels, dyadicValue f s level) volume a b := by
  have h := IntervalIntegrable.sum (Finset.range levels)
    (fun level _ => bounded_profile_intervalIntegrable (dyadicValue_measurable hmeas level)
      (fun s => dyadicValue_unit hunit s level) a b)
  convert h using 1
  funext s
  simp only [Finset.sum_apply]

/-- Each finite cover cell integrates to the rational value checked in its certificate. -/
theorem CertificateProfileBounds.cell_integral_bound {certificate : Certificate} {f : ℝ → ℝ}
    (hf : CertificateProfileBounds certificate f) {cell : CertificateCell}
    (hvalid : CellCoverValid certificate cell) (horder : cell.lower ≤ cell.upper) :
    2 * (∫ s in (cell.lower : ℝ)..(cell.upper : ℝ),
      ∑ level ∈ Finset.range certificate.levels, dyadicValue f s level) ≤ (cellIntegral cell : ℝ) := by
  have hF := dyadicPrefix_intervalIntegrable hf.measurable (fun t => ⟨hf.nonneg t, hf.le_one t⟩)
    certificate.levels (cell.lower : ℝ) (cell.upper : ℝ)
  have hG : IntervalIntegrable (fun s : ℝ => (cell.constant : ℝ) + (cell.slope : ℝ) * s)
      volume (cell.lower : ℝ) (cell.upper : ℝ) :=
    intervalIntegrable_const.add (intervalIntegral.intervalIntegrable_id.const_mul _)
  have hbound : ∀ᵐ s ∂volume.restrict (Set.Icc (cell.lower : ℝ) (cell.upper : ℝ)),
      (∑ level ∈ Finset.range certificate.levels, dyadicValue f s level) ≤
        (cell.constant : ℝ) + (cell.slope : ℝ) * s := by
    simpa only [Fin.sum_univ_eq_sum_range] using hf.cell_bound hvalid
  have hmono := intervalIntegral.integral_mono_ae_restrict (show (cell.lower : ℝ) ≤ (cell.upper : ℝ) by exact_mod_cast horder)
    hF hG hbound
  have hvalue : 2 * (∫ s in (cell.lower : ℝ)..(cell.upper : ℝ),
      (cell.constant : ℝ) + (cell.slope : ℝ) * s) = (cellIntegral cell : ℝ) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (intervalIntegral.intervalIntegrable_id.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    unfold cellIntegral
    push_cast
    simp only [smul_eq_mul]
    ring
  rw [← hvalue]
  exact mul_le_mul_of_nonneg_left hmono (by norm_num)

end Erdos197Density.Certificates

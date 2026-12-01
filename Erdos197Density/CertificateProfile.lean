import Erdos197Density.CertificateCheck
import Erdos197Density.Profile

/-! Analytic bounds supplied by the row prices used in a finite certificate. -/

namespace Erdos197Density.Certificates

open MeasureTheory

noncomputable def AffineBound.value (line : AffineBound) (t : ℝ) : ℝ :=
  (line.constant : ℝ) + (line.slope : ℝ) * t

structure CertificateProfileBounds (certificate : Certificate) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ t, 0 ≤ f t
  le_one : ∀ t, f t ≤ 1
  support : ∀ t, t ∉ Set.Icc 0 1 → f t = 0
  line_bound : ∀ line ∈ certificate.lines.toList,
    ∀ᵐ t ∂volume.restrict (Set.Icc (line.lower : ℝ) (line.upper : ℝ)),
      if line.source.isJoint then
        f t + 2 * f (2 * t) ≤ line.value t / 2
      else f t ≤ line.value t

end Erdos197Density.Certificates

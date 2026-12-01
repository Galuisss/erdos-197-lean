import Erdos197Density.CertificateCheck.Soundness
import Erdos197Density.CertificateCheck.Verified

namespace Erdos197Density.Certificates

/-- The first checked cover bounds the mass of every profile satisfying its actual line bounds. -/
theorem upperDensityCertificate_profileMass_lt {f : ℝ → ℝ}
    (hf : CertificateProfileBounds upperDensityCertificate f) :
    profileMass f < (463062 / 1000000 : ℝ) :=
  (certificate_profileMass_le_bound upperDensityCertificate_valid hf).trans_lt
    (by simpa only [Rat.cast_div, Rat.cast_ofNat] using
      ((Rat.cast_lt (K := ℝ)).mpr upperDensityCertificate_bound))

/-- The second checked cover gives the mass bound used at the doubling cut. -/
theorem lowerDensityCertificate_profileMass_lt {f : ℝ → ℝ}
    (hf : CertificateProfileBounds lowerDensityCertificate f) :
    profileMass f < (493890 / 1000000 : ℝ) :=
  (certificate_profileMass_le_bound lowerDensityCertificate_valid hf).trans_lt
    (by simpa only [Rat.cast_div, Rat.cast_ofNat] using
      ((Rat.cast_lt (K := ℝ)).mpr lowerDensityCertificate_bound))

end Erdos197Density.Certificates

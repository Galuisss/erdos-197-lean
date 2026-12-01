import Erdos197Density.SingleCertificateCheck.Oracle
import Erdos197Density.SourceCheck.Verified

namespace Erdos197Density

theorem discordanceStatement_of_requiredPrices
    (hprices : ∀ i, i < Rows.requiredPriceWitness.size → (Rows.requiredPriceWitness.entry i).Valid) :
    DiscordanceStatement := by
  apply discordanceStatement_of_finite_line_bounds
  · simpa only [Certificates.single66Certificate, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      Certificates.SourceCheck.single66CertificateSources_sound hprices
  · simpa only [Certificates.single43Certificate, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      Certificates.SourceCheck.single43CertificateSources_sound hprices

end Erdos197Density

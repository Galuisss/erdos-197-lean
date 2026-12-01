import Erdos197Density.JointOracle
import Erdos197Density.SourceCheck.Verified

namespace Erdos197Density

theorem jointDifferenceBounds_of_requiredPrices
    (hprices : ∀ i, i < Rows.requiredPriceWitness.size → (Rows.requiredPriceWitness.entry i).Valid) :
    JointDifferenceBounds :=
  jointDifferenceBounds_of_line_sound
    (Certificates.SourceCheck.upperDensityCertificateSources_sound hprices)
    (Certificates.SourceCheck.lowerDensityCertificateSources_sound hprices)

end Erdos197Density

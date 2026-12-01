import Erdos197Density.CertificateData.Lower
import Erdos197Density.CertificateData.SourceRules
import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.SourceCheck.Lower001

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Certificates.SourceCheck

open Erdos197Density.Rows

theorem lowerDensityCertificateSourceCheck024 : checkRange 515 384 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck025 : checkRange 515 400 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck026 : checkRange 515 416 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck027 : checkRange 515 432 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck028 : checkRange 515 448 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck029 : checkRange 515 464 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck030 : checkRange 515 480 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck031 : checkRange 515 496 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

end Erdos197Density.Certificates.SourceCheck

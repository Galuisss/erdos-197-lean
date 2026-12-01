import Erdos197Density.CertificateData.Lower
import Erdos197Density.CertificateData.SourceRules
import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.SourceCheck.Lower000

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Certificates.SourceCheck

open Erdos197Density.Rows

theorem lowerDensityCertificateSourceCheck016 : checkRange 515 256 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck017 : checkRange 515 272 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck018 : checkRange 515 288 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck019 : checkRange 515 304 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck020 : checkRange 515 320 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck021 : checkRange 515 336 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck022 : checkRange 515 352 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck023 : checkRange 515 368 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

end Erdos197Density.Certificates.SourceCheck

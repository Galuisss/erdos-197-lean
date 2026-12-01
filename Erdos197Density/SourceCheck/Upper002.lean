import Erdos197Density.CertificateData.Upper
import Erdos197Density.CertificateData.SourceRules
import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.SourceCheck.Upper000

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Certificates.SourceCheck

open Erdos197Density.Rows

theorem upperDensityCertificateSourceCheck016 : checkRange 561 256 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck017 : checkRange 561 272 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck018 : checkRange 561 288 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck019 : checkRange 561 304 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck020 : checkRange 561 320 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck021 : checkRange 561 336 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck022 : checkRange 561 352 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck023 : checkRange 561 368 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

end Erdos197Density.Certificates.SourceCheck

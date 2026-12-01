import Erdos197Density.CertificateData.Upper
import Erdos197Density.CertificateData.SourceRules
import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.SourceCheck.Upper001

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Certificates.SourceCheck

open Erdos197Density.Rows

theorem upperDensityCertificateSourceCheck024 : checkRange 561 384 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck025 : checkRange 561 400 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck026 : checkRange 561 416 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck027 : checkRange 561 432 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck028 : checkRange 561 448 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck029 : checkRange 561 464 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck030 : checkRange 561 480 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck031 : checkRange 561 496 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

end Erdos197Density.Certificates.SourceCheck

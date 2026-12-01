import Erdos197Density.CertificateData.Upper
import Erdos197Density.CertificateData.SourceRules
import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.SourceCheck.Upper002

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Certificates.SourceCheck

open Erdos197Density.Rows

theorem upperDensityCertificateSourceCheck032 : checkRange 561 512 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck033 : checkRange 561 528 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck034 : checkRange 561 544 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck035 : checkRange 561 560 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

end Erdos197Density.Certificates.SourceCheck

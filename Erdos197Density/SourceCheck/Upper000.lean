import Erdos197Density.CertificateData.Upper
import Erdos197Density.CertificateData.SourceRules
import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.Rows.RangeCheck

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Certificates.SourceCheck

open Erdos197Density.Rows

theorem upperDensityCertificateSourceCheck000 : checkRange 561 0 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck001 : checkRange 561 16 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck002 : checkRange 561 32 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck003 : checkRange 561 48 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck004 : checkRange 561 64 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck005 : checkRange 561 80 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck006 : checkRange 561 96 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck007 : checkRange 561 112 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

end Erdos197Density.Certificates.SourceCheck

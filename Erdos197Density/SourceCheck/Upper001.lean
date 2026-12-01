import Erdos197Density.CertificateData.Upper
import Erdos197Density.CertificateData.SourceRules
import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.Rows.RangeCheck

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Certificates.SourceCheck

open Erdos197Density.Rows

theorem upperDensityCertificateSourceCheck008 : checkRange 561 128 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck009 : checkRange 561 144 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck010 : checkRange 561 160 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck011 : checkRange 561 176 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck012 : checkRange 561 192 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck013 : checkRange 561 208 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck014 : checkRange 561 224 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

theorem upperDensityCertificateSourceCheck015 : checkRange 561 240 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
  decide +kernel

end Erdos197Density.Certificates.SourceCheck

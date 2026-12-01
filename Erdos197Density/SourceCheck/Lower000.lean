import Erdos197Density.CertificateData.Lower
import Erdos197Density.CertificateData.SourceRules
import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.Rows.RangeCheck

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Certificates.SourceCheck

open Erdos197Density.Rows

theorem lowerDensityCertificateSourceCheck000 : checkRange 515 0 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck001 : checkRange 515 16 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck002 : checkRange 515 32 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck003 : checkRange 515 48 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck004 : checkRange 515 64 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck005 : checkRange 515 80 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck006 : checkRange 515 96 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck007 : checkRange 515 112 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

end Erdos197Density.Certificates.SourceCheck

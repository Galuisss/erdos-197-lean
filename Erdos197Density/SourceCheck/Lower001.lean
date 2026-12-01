import Erdos197Density.CertificateData.Lower
import Erdos197Density.CertificateData.SourceRules
import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.Rows.RangeCheck

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Certificates.SourceCheck

open Erdos197Density.Rows

theorem lowerDensityCertificateSourceCheck008 : checkRange 515 128 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck009 : checkRange 515 144 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck010 : checkRange 515 160 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck011 : checkRange 515 176 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck012 : checkRange 515 192 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck013 : checkRange 515 208 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck014 : checkRange 515 224 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

theorem lowerDensityCertificateSourceCheck015 : checkRange 515 240 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

end Erdos197Density.Certificates.SourceCheck

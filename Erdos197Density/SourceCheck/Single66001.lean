import Erdos197Density.CertificateData.Single66
import Erdos197Density.CertificateData.SourceRules
import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.Rows.RangeCheck

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Certificates.SourceCheck

open Erdos197Density.Rows

theorem single66CertificateSourceCheck008 : checkRange 405 128 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck009 : checkRange 405 144 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck010 : checkRange 405 160 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck011 : checkRange 405 176 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck012 : checkRange 405 192 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck013 : checkRange 405 208 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck014 : checkRange 405 224 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck015 : checkRange 405 240 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

end Erdos197Density.Certificates.SourceCheck

import Erdos197Density.CertificateData.Single66
import Erdos197Density.CertificateData.SourceRules
import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.Rows.RangeCheck

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Certificates.SourceCheck

open Erdos197Density.Rows

theorem single66CertificateSourceCheck000 : checkRange 405 0 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck001 : checkRange 405 16 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck002 : checkRange 405 32 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck003 : checkRange 405 48 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck004 : checkRange 405 64 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck005 : checkRange 405 80 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck006 : checkRange 405 96 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck007 : checkRange 405 112 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

end Erdos197Density.Certificates.SourceCheck

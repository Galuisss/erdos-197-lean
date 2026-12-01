import Erdos197Density.CertificateData.Single66
import Erdos197Density.CertificateData.SourceRules
import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.SourceCheck.Single66001

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Certificates.SourceCheck

open Erdos197Density.Rows

theorem single66CertificateSourceCheck024 : checkRange 405 384 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck025 : checkRange 405 400 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

end Erdos197Density.Certificates.SourceCheck

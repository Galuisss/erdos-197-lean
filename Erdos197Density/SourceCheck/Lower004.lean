import Erdos197Density.CertificateData.Lower
import Erdos197Density.CertificateData.SourceRules
import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.SourceCheck.Lower002

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Certificates.SourceCheck

open Erdos197Density.Rows

theorem lowerDensityCertificateSourceCheck032 : checkRange 515 512 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
  decide +kernel

end Erdos197Density.Certificates.SourceCheck

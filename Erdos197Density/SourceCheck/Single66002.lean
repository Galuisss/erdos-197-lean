import Erdos197Density.CertificateData.Single66
import Erdos197Density.CertificateData.SourceRules
import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.SourceCheck.Single66000

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Certificates.SourceCheck

open Erdos197Density.Rows

theorem single66CertificateSourceCheck016 : checkRange 405 256 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck017 : checkRange 405 272 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck018 : checkRange 405 288 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck019 : checkRange 405 304 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck020 : checkRange 405 320 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck021 : checkRange 405 336 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck022 : checkRange 405 352 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

theorem single66CertificateSourceCheck023 : checkRange 405 368 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
  decide +kernel

end Erdos197Density.Certificates.SourceCheck

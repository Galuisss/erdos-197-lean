import Erdos197Density.CertificateData.Single43
import Erdos197Density.CertificateData.SourceRules
import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.SourceCheck.Single43000

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Certificates.SourceCheck

open Erdos197Density.Rows

theorem single43CertificateSourceCheck016 : checkRange 337 256 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

theorem single43CertificateSourceCheck017 : checkRange 337 272 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

theorem single43CertificateSourceCheck018 : checkRange 337 288 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

theorem single43CertificateSourceCheck019 : checkRange 337 304 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

theorem single43CertificateSourceCheck020 : checkRange 337 320 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

theorem single43CertificateSourceCheck021 : checkRange 337 336 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

end Erdos197Density.Certificates.SourceCheck

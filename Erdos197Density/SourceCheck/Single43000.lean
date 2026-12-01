import Erdos197Density.CertificateData.Single43
import Erdos197Density.CertificateData.SourceRules
import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.Rows.RangeCheck

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Certificates.SourceCheck

open Erdos197Density.Rows

theorem single43CertificateSourceCheck000 : checkRange 337 0 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

theorem single43CertificateSourceCheck001 : checkRange 337 16 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

theorem single43CertificateSourceCheck002 : checkRange 337 32 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

theorem single43CertificateSourceCheck003 : checkRange 337 48 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

theorem single43CertificateSourceCheck004 : checkRange 337 64 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

theorem single43CertificateSourceCheck005 : checkRange 337 80 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

theorem single43CertificateSourceCheck006 : checkRange 337 96 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

theorem single43CertificateSourceCheck007 : checkRange 337 112 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

end Erdos197Density.Certificates.SourceCheck

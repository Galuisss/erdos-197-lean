import Erdos197Density.CertificateData.Single43
import Erdos197Density.CertificateData.SourceRules
import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.Rows.RangeCheck

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Certificates.SourceCheck

open Erdos197Density.Rows

theorem single43CertificateSourceCheck008 : checkRange 337 128 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

theorem single43CertificateSourceCheck009 : checkRange 337 144 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

theorem single43CertificateSourceCheck010 : checkRange 337 160 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

theorem single43CertificateSourceCheck011 : checkRange 337 176 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

theorem single43CertificateSourceCheck012 : checkRange 337 192 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

theorem single43CertificateSourceCheck013 : checkRange 337 208 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

theorem single43CertificateSourceCheck014 : checkRange 337 224 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

theorem single43CertificateSourceCheck015 : checkRange 337 240 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
  decide +kernel

end Erdos197Density.Certificates.SourceCheck

import Erdos197Density.CertificateCheck.LowerChunk10

/-! Kernel checks of bounded-size certificate cell chunks. -/

namespace Erdos197Density.Certificates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem lowerDensityCertificate_cellChunk88 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[88]!
      lowerDensityCertificateCellIntegrals[88]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk89 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[89]!
      lowerDensityCertificateCellIntegrals[89]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk90 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[90]!
      lowerDensityCertificateCellIntegrals[90]! = true := by
  decide +kernel

end Erdos197Density.Certificates

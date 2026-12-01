import Erdos197Density.CertificateCheck.LowerChunk02

/-! Kernel checks of bounded-size certificate cell chunks. -/

namespace Erdos197Density.Certificates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem lowerDensityCertificate_cellChunk24 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[24]!
      lowerDensityCertificateCellIntegrals[24]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk25 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[25]!
      lowerDensityCertificateCellIntegrals[25]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk26 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[26]!
      lowerDensityCertificateCellIntegrals[26]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk27 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[27]!
      lowerDensityCertificateCellIntegrals[27]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk28 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[28]!
      lowerDensityCertificateCellIntegrals[28]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk29 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[29]!
      lowerDensityCertificateCellIntegrals[29]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk30 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[30]!
      lowerDensityCertificateCellIntegrals[30]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk31 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[31]!
      lowerDensityCertificateCellIntegrals[31]! = true := by
  decide +kernel

end Erdos197Density.Certificates

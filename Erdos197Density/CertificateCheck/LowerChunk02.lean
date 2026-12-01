import Erdos197Density.CertificateCheck.LowerChunk01

/-! Kernel checks of bounded-size certificate cell chunks. -/

namespace Erdos197Density.Certificates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem lowerDensityCertificate_cellChunk16 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[16]!
      lowerDensityCertificateCellIntegrals[16]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk17 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[17]!
      lowerDensityCertificateCellIntegrals[17]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk18 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[18]!
      lowerDensityCertificateCellIntegrals[18]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk19 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[19]!
      lowerDensityCertificateCellIntegrals[19]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk20 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[20]!
      lowerDensityCertificateCellIntegrals[20]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk21 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[21]!
      lowerDensityCertificateCellIntegrals[21]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk22 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[22]!
      lowerDensityCertificateCellIntegrals[22]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk23 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[23]!
      lowerDensityCertificateCellIntegrals[23]! = true := by
  decide +kernel

end Erdos197Density.Certificates

import Erdos197Density.CertificateCheck.LowerChunk07

/-! Kernel checks of bounded-size certificate cell chunks. -/

namespace Erdos197Density.Certificates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem lowerDensityCertificate_cellChunk64 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[64]!
      lowerDensityCertificateCellIntegrals[64]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk65 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[65]!
      lowerDensityCertificateCellIntegrals[65]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk66 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[66]!
      lowerDensityCertificateCellIntegrals[66]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk67 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[67]!
      lowerDensityCertificateCellIntegrals[67]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk68 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[68]!
      lowerDensityCertificateCellIntegrals[68]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk69 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[69]!
      lowerDensityCertificateCellIntegrals[69]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk70 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[70]!
      lowerDensityCertificateCellIntegrals[70]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk71 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[71]!
      lowerDensityCertificateCellIntegrals[71]! = true := by
  decide +kernel

end Erdos197Density.Certificates

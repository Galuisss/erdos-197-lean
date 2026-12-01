import Erdos197Density.CertificateCheck.LowerChunk00

/-! Kernel checks of bounded-size certificate cell chunks. -/

namespace Erdos197Density.Certificates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem lowerDensityCertificate_cellChunk8 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[8]!
      lowerDensityCertificateCellIntegrals[8]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk9 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[9]!
      lowerDensityCertificateCellIntegrals[9]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk10 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[10]!
      lowerDensityCertificateCellIntegrals[10]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk11 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[11]!
      lowerDensityCertificateCellIntegrals[11]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk12 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[12]!
      lowerDensityCertificateCellIntegrals[12]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk13 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[13]!
      lowerDensityCertificateCellIntegrals[13]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk14 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[14]!
      lowerDensityCertificateCellIntegrals[14]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk15 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[15]!
      lowerDensityCertificateCellIntegrals[15]! = true := by
  decide +kernel

end Erdos197Density.Certificates

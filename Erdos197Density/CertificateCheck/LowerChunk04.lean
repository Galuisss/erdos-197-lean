import Erdos197Density.CertificateCheck.LowerChunk03

/-! Kernel checks of bounded-size certificate cell chunks. -/

namespace Erdos197Density.Certificates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem lowerDensityCertificate_cellChunk32 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[32]!
      lowerDensityCertificateCellIntegrals[32]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk33 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[33]!
      lowerDensityCertificateCellIntegrals[33]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk34 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[34]!
      lowerDensityCertificateCellIntegrals[34]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk35 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[35]!
      lowerDensityCertificateCellIntegrals[35]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk36 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[36]!
      lowerDensityCertificateCellIntegrals[36]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk37 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[37]!
      lowerDensityCertificateCellIntegrals[37]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk38 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[38]!
      lowerDensityCertificateCellIntegrals[38]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk39 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[39]!
      lowerDensityCertificateCellIntegrals[39]! = true := by
  decide +kernel

end Erdos197Density.Certificates

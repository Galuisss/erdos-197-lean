import Erdos197Density.CertificateCheck.UpperChunk03

/-! Kernel checks of bounded-size certificate cell chunks. -/

namespace Erdos197Density.Certificates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem upperDensityCertificate_cellChunk32 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[32]!
      upperDensityCertificateCellIntegrals[32]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk33 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[33]!
      upperDensityCertificateCellIntegrals[33]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk34 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[34]!
      upperDensityCertificateCellIntegrals[34]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk35 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[35]!
      upperDensityCertificateCellIntegrals[35]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk36 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[36]!
      upperDensityCertificateCellIntegrals[36]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk37 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[37]!
      upperDensityCertificateCellIntegrals[37]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk38 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[38]!
      upperDensityCertificateCellIntegrals[38]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk39 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[39]!
      upperDensityCertificateCellIntegrals[39]! = true := by
  decide +kernel

end Erdos197Density.Certificates

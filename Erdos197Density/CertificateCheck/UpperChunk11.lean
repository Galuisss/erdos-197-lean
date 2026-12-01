import Erdos197Density.CertificateCheck.UpperChunk10

/-! Kernel checks of bounded-size certificate cell chunks. -/

namespace Erdos197Density.Certificates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem upperDensityCertificate_cellChunk88 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[88]!
      upperDensityCertificateCellIntegrals[88]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk89 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[89]!
      upperDensityCertificateCellIntegrals[89]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk90 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[90]!
      upperDensityCertificateCellIntegrals[90]! = true := by
  decide +kernel

end Erdos197Density.Certificates

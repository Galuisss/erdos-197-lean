import Erdos197Density.CertificateCheck.UpperChunk07

/-! Kernel checks of bounded-size certificate cell chunks. -/

namespace Erdos197Density.Certificates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem upperDensityCertificate_cellChunk64 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[64]!
      upperDensityCertificateCellIntegrals[64]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk65 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[65]!
      upperDensityCertificateCellIntegrals[65]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk66 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[66]!
      upperDensityCertificateCellIntegrals[66]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk67 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[67]!
      upperDensityCertificateCellIntegrals[67]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk68 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[68]!
      upperDensityCertificateCellIntegrals[68]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk69 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[69]!
      upperDensityCertificateCellIntegrals[69]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk70 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[70]!
      upperDensityCertificateCellIntegrals[70]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk71 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[71]!
      upperDensityCertificateCellIntegrals[71]! = true := by
  decide +kernel

end Erdos197Density.Certificates

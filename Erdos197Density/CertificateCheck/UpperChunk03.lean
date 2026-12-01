import Erdos197Density.CertificateCheck.UpperChunk02

/-! Kernel checks of bounded-size certificate cell chunks. -/

namespace Erdos197Density.Certificates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem upperDensityCertificate_cellChunk24 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[24]!
      upperDensityCertificateCellIntegrals[24]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk25 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[25]!
      upperDensityCertificateCellIntegrals[25]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk26 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[26]!
      upperDensityCertificateCellIntegrals[26]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk27 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[27]!
      upperDensityCertificateCellIntegrals[27]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk28 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[28]!
      upperDensityCertificateCellIntegrals[28]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk29 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[29]!
      upperDensityCertificateCellIntegrals[29]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk30 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[30]!
      upperDensityCertificateCellIntegrals[30]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk31 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[31]!
      upperDensityCertificateCellIntegrals[31]! = true := by
  decide +kernel

end Erdos197Density.Certificates

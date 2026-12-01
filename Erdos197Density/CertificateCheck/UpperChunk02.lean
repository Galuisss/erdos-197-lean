import Erdos197Density.CertificateCheck.UpperChunk01

/-! Kernel checks of bounded-size certificate cell chunks. -/

namespace Erdos197Density.Certificates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem upperDensityCertificate_cellChunk16 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[16]!
      upperDensityCertificateCellIntegrals[16]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk17 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[17]!
      upperDensityCertificateCellIntegrals[17]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk18 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[18]!
      upperDensityCertificateCellIntegrals[18]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk19 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[19]!
      upperDensityCertificateCellIntegrals[19]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk20 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[20]!
      upperDensityCertificateCellIntegrals[20]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk21 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[21]!
      upperDensityCertificateCellIntegrals[21]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk22 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[22]!
      upperDensityCertificateCellIntegrals[22]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk23 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[23]!
      upperDensityCertificateCellIntegrals[23]! = true := by
  decide +kernel

end Erdos197Density.Certificates

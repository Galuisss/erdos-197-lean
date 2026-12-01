import Erdos197Density.CertificateCheck.UpperChunk00

/-! Kernel checks of bounded-size certificate cell chunks. -/

namespace Erdos197Density.Certificates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem upperDensityCertificate_cellChunk8 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[8]!
      upperDensityCertificateCellIntegrals[8]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk9 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[9]!
      upperDensityCertificateCellIntegrals[9]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk10 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[10]!
      upperDensityCertificateCellIntegrals[10]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk11 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[11]!
      upperDensityCertificateCellIntegrals[11]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk12 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[12]!
      upperDensityCertificateCellIntegrals[12]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk13 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[13]!
      upperDensityCertificateCellIntegrals[13]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk14 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[14]!
      upperDensityCertificateCellIntegrals[14]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk15 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[15]!
      upperDensityCertificateCellIntegrals[15]! = true := by
  decide +kernel

end Erdos197Density.Certificates

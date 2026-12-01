import Erdos197Density.CertificateCheck.UpperChunk09

/-! Kernel checks of bounded-size certificate cell chunks. -/

namespace Erdos197Density.Certificates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem upperDensityCertificate_cellChunk80 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[80]!
      upperDensityCertificateCellIntegrals[80]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk81 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[81]!
      upperDensityCertificateCellIntegrals[81]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk82 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[82]!
      upperDensityCertificateCellIntegrals[82]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk83 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[83]!
      upperDensityCertificateCellIntegrals[83]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk84 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[84]!
      upperDensityCertificateCellIntegrals[84]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk85 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[85]!
      upperDensityCertificateCellIntegrals[85]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk86 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[86]!
      upperDensityCertificateCellIntegrals[86]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk87 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[87]!
      upperDensityCertificateCellIntegrals[87]! = true := by
  decide +kernel

end Erdos197Density.Certificates

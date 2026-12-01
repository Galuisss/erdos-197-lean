import Erdos197Density.CertificateCheck.Chunks
import Erdos197Density.CertificateData.Upper

/-! Kernel checks of bounded-size certificate cell chunks. -/

namespace Erdos197Density.Certificates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem upperDensityCertificate_cellChunk0 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[0]!
      upperDensityCertificateCellIntegrals[0]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk1 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[1]!
      upperDensityCertificateCellIntegrals[1]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk2 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[2]!
      upperDensityCertificateCellIntegrals[2]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk3 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[3]!
      upperDensityCertificateCellIntegrals[3]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk4 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[4]!
      upperDensityCertificateCellIntegrals[4]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk5 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[5]!
      upperDensityCertificateCellIntegrals[5]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk6 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[6]!
      upperDensityCertificateCellIntegrals[6]! = true := by
  decide +kernel

theorem upperDensityCertificate_cellChunk7 :
    checkCellChunk upperDensityCertificate upperDensityCertificateCellChunks[7]!
      upperDensityCertificateCellIntegrals[7]! = true := by
  decide +kernel

end Erdos197Density.Certificates

import Erdos197Density.CertificateCheck.UpperChunk11
import Erdos197Density.CertificateData.Lower

/-! Kernel checks of bounded-size certificate cell chunks. -/

namespace Erdos197Density.Certificates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem lowerDensityCertificate_cellChunk0 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[0]!
      lowerDensityCertificateCellIntegrals[0]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk1 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[1]!
      lowerDensityCertificateCellIntegrals[1]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk2 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[2]!
      lowerDensityCertificateCellIntegrals[2]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk3 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[3]!
      lowerDensityCertificateCellIntegrals[3]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk4 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[4]!
      lowerDensityCertificateCellIntegrals[4]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk5 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[5]!
      lowerDensityCertificateCellIntegrals[5]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk6 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[6]!
      lowerDensityCertificateCellIntegrals[6]! = true := by
  decide +kernel

theorem lowerDensityCertificate_cellChunk7 :
    checkCellChunk lowerDensityCertificate lowerDensityCertificateCellChunks[7]!
      lowerDensityCertificateCellIntegrals[7]! = true := by
  decide +kernel

end Erdos197Density.Certificates

import Erdos197Density.CertificateCheck.LowerChunk11

/-! Kernel-verified arithmetic of the two supplied path-cover certificates. -/

namespace Erdos197Density.Certificates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem upperDensityCertificate_lineChunks :
    ∀ lines ∈ upperDensityCertificateLineChunks, checkLineChunk lines = true := by
  decide +kernel

private theorem upperDensityCertificate_cellChunks :
    List.Forall₂
      (fun cells integral => checkCellChunk upperDensityCertificate cells integral = true)
      upperDensityCertificateCellChunks upperDensityCertificateCellIntegrals := by
  exact List.Forall₂.cons upperDensityCertificate_cellChunk0 (List.Forall₂.cons upperDensityCertificate_cellChunk1 (List.Forall₂.cons upperDensityCertificate_cellChunk2 (List.Forall₂.cons upperDensityCertificate_cellChunk3 (List.Forall₂.cons upperDensityCertificate_cellChunk4 (List.Forall₂.cons upperDensityCertificate_cellChunk5 (List.Forall₂.cons upperDensityCertificate_cellChunk6 (List.Forall₂.cons upperDensityCertificate_cellChunk7 (List.Forall₂.cons upperDensityCertificate_cellChunk8 (List.Forall₂.cons upperDensityCertificate_cellChunk9 (List.Forall₂.cons upperDensityCertificate_cellChunk10 (List.Forall₂.cons upperDensityCertificate_cellChunk11 (List.Forall₂.cons upperDensityCertificate_cellChunk12 (List.Forall₂.cons upperDensityCertificate_cellChunk13 (List.Forall₂.cons upperDensityCertificate_cellChunk14 (List.Forall₂.cons upperDensityCertificate_cellChunk15 (List.Forall₂.cons upperDensityCertificate_cellChunk16 (List.Forall₂.cons upperDensityCertificate_cellChunk17 (List.Forall₂.cons upperDensityCertificate_cellChunk18 (List.Forall₂.cons upperDensityCertificate_cellChunk19 (List.Forall₂.cons upperDensityCertificate_cellChunk20 (List.Forall₂.cons upperDensityCertificate_cellChunk21 (List.Forall₂.cons upperDensityCertificate_cellChunk22 (List.Forall₂.cons upperDensityCertificate_cellChunk23 (List.Forall₂.cons upperDensityCertificate_cellChunk24 (List.Forall₂.cons upperDensityCertificate_cellChunk25 (List.Forall₂.cons upperDensityCertificate_cellChunk26 (List.Forall₂.cons upperDensityCertificate_cellChunk27 (List.Forall₂.cons upperDensityCertificate_cellChunk28 (List.Forall₂.cons upperDensityCertificate_cellChunk29 (List.Forall₂.cons upperDensityCertificate_cellChunk30 (List.Forall₂.cons upperDensityCertificate_cellChunk31 (List.Forall₂.cons upperDensityCertificate_cellChunk32 (List.Forall₂.cons upperDensityCertificate_cellChunk33 (List.Forall₂.cons upperDensityCertificate_cellChunk34 (List.Forall₂.cons upperDensityCertificate_cellChunk35 (List.Forall₂.cons upperDensityCertificate_cellChunk36 (List.Forall₂.cons upperDensityCertificate_cellChunk37 (List.Forall₂.cons upperDensityCertificate_cellChunk38 (List.Forall₂.cons upperDensityCertificate_cellChunk39 (List.Forall₂.cons upperDensityCertificate_cellChunk40 (List.Forall₂.cons upperDensityCertificate_cellChunk41 (List.Forall₂.cons upperDensityCertificate_cellChunk42 (List.Forall₂.cons upperDensityCertificate_cellChunk43 (List.Forall₂.cons upperDensityCertificate_cellChunk44 (List.Forall₂.cons upperDensityCertificate_cellChunk45 (List.Forall₂.cons upperDensityCertificate_cellChunk46 (List.Forall₂.cons upperDensityCertificate_cellChunk47 (List.Forall₂.cons upperDensityCertificate_cellChunk48 (List.Forall₂.cons upperDensityCertificate_cellChunk49 (List.Forall₂.cons upperDensityCertificate_cellChunk50 (List.Forall₂.cons upperDensityCertificate_cellChunk51 (List.Forall₂.cons upperDensityCertificate_cellChunk52 (List.Forall₂.cons upperDensityCertificate_cellChunk53 (List.Forall₂.cons upperDensityCertificate_cellChunk54 (List.Forall₂.cons upperDensityCertificate_cellChunk55 (List.Forall₂.cons upperDensityCertificate_cellChunk56 (List.Forall₂.cons upperDensityCertificate_cellChunk57 (List.Forall₂.cons upperDensityCertificate_cellChunk58 (List.Forall₂.cons upperDensityCertificate_cellChunk59 (List.Forall₂.cons upperDensityCertificate_cellChunk60 (List.Forall₂.cons upperDensityCertificate_cellChunk61 (List.Forall₂.cons upperDensityCertificate_cellChunk62 (List.Forall₂.cons upperDensityCertificate_cellChunk63 (List.Forall₂.cons upperDensityCertificate_cellChunk64 (List.Forall₂.cons upperDensityCertificate_cellChunk65 (List.Forall₂.cons upperDensityCertificate_cellChunk66 (List.Forall₂.cons upperDensityCertificate_cellChunk67 (List.Forall₂.cons upperDensityCertificate_cellChunk68 (List.Forall₂.cons upperDensityCertificate_cellChunk69 (List.Forall₂.cons upperDensityCertificate_cellChunk70 (List.Forall₂.cons upperDensityCertificate_cellChunk71 (List.Forall₂.cons upperDensityCertificate_cellChunk72 (List.Forall₂.cons upperDensityCertificate_cellChunk73 (List.Forall₂.cons upperDensityCertificate_cellChunk74 (List.Forall₂.cons upperDensityCertificate_cellChunk75 (List.Forall₂.cons upperDensityCertificate_cellChunk76 (List.Forall₂.cons upperDensityCertificate_cellChunk77 (List.Forall₂.cons upperDensityCertificate_cellChunk78 (List.Forall₂.cons upperDensityCertificate_cellChunk79 (List.Forall₂.cons upperDensityCertificate_cellChunk80 (List.Forall₂.cons upperDensityCertificate_cellChunk81 (List.Forall₂.cons upperDensityCertificate_cellChunk82 (List.Forall₂.cons upperDensityCertificate_cellChunk83 (List.Forall₂.cons upperDensityCertificate_cellChunk84 (List.Forall₂.cons upperDensityCertificate_cellChunk85 (List.Forall₂.cons upperDensityCertificate_cellChunk86 (List.Forall₂.cons upperDensityCertificate_cellChunk87 (List.Forall₂.cons upperDensityCertificate_cellChunk88 (List.Forall₂.cons upperDensityCertificate_cellChunk89 (List.Forall₂.cons upperDensityCertificate_cellChunk90 (List.Forall₂.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem upperDensityCertificate_valid : ArithmeticValid upperDensityCertificate := by
  apply arithmeticValid_of_chunks
    (lineChunks := upperDensityCertificateLineChunks)
    (cellChunks := upperDensityCertificateCellChunks)
    (integrals := upperDensityCertificateCellIntegrals)
  · rfl
  · rfl
  · exact upperDensityCertificate_lineChunks
  · exact upperDensityCertificate_cellChunks
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem upperDensityCertificate_checked : checkArithmetic upperDensityCertificate = true :=
  checkArithmetic_complete upperDensityCertificate_valid

private theorem lowerDensityCertificate_lineChunks :
    ∀ lines ∈ lowerDensityCertificateLineChunks, checkLineChunk lines = true := by
  decide +kernel

private theorem lowerDensityCertificate_cellChunks :
    List.Forall₂
      (fun cells integral => checkCellChunk lowerDensityCertificate cells integral = true)
      lowerDensityCertificateCellChunks lowerDensityCertificateCellIntegrals := by
  exact List.Forall₂.cons lowerDensityCertificate_cellChunk0 (List.Forall₂.cons lowerDensityCertificate_cellChunk1 (List.Forall₂.cons lowerDensityCertificate_cellChunk2 (List.Forall₂.cons lowerDensityCertificate_cellChunk3 (List.Forall₂.cons lowerDensityCertificate_cellChunk4 (List.Forall₂.cons lowerDensityCertificate_cellChunk5 (List.Forall₂.cons lowerDensityCertificate_cellChunk6 (List.Forall₂.cons lowerDensityCertificate_cellChunk7 (List.Forall₂.cons lowerDensityCertificate_cellChunk8 (List.Forall₂.cons lowerDensityCertificate_cellChunk9 (List.Forall₂.cons lowerDensityCertificate_cellChunk10 (List.Forall₂.cons lowerDensityCertificate_cellChunk11 (List.Forall₂.cons lowerDensityCertificate_cellChunk12 (List.Forall₂.cons lowerDensityCertificate_cellChunk13 (List.Forall₂.cons lowerDensityCertificate_cellChunk14 (List.Forall₂.cons lowerDensityCertificate_cellChunk15 (List.Forall₂.cons lowerDensityCertificate_cellChunk16 (List.Forall₂.cons lowerDensityCertificate_cellChunk17 (List.Forall₂.cons lowerDensityCertificate_cellChunk18 (List.Forall₂.cons lowerDensityCertificate_cellChunk19 (List.Forall₂.cons lowerDensityCertificate_cellChunk20 (List.Forall₂.cons lowerDensityCertificate_cellChunk21 (List.Forall₂.cons lowerDensityCertificate_cellChunk22 (List.Forall₂.cons lowerDensityCertificate_cellChunk23 (List.Forall₂.cons lowerDensityCertificate_cellChunk24 (List.Forall₂.cons lowerDensityCertificate_cellChunk25 (List.Forall₂.cons lowerDensityCertificate_cellChunk26 (List.Forall₂.cons lowerDensityCertificate_cellChunk27 (List.Forall₂.cons lowerDensityCertificate_cellChunk28 (List.Forall₂.cons lowerDensityCertificate_cellChunk29 (List.Forall₂.cons lowerDensityCertificate_cellChunk30 (List.Forall₂.cons lowerDensityCertificate_cellChunk31 (List.Forall₂.cons lowerDensityCertificate_cellChunk32 (List.Forall₂.cons lowerDensityCertificate_cellChunk33 (List.Forall₂.cons lowerDensityCertificate_cellChunk34 (List.Forall₂.cons lowerDensityCertificate_cellChunk35 (List.Forall₂.cons lowerDensityCertificate_cellChunk36 (List.Forall₂.cons lowerDensityCertificate_cellChunk37 (List.Forall₂.cons lowerDensityCertificate_cellChunk38 (List.Forall₂.cons lowerDensityCertificate_cellChunk39 (List.Forall₂.cons lowerDensityCertificate_cellChunk40 (List.Forall₂.cons lowerDensityCertificate_cellChunk41 (List.Forall₂.cons lowerDensityCertificate_cellChunk42 (List.Forall₂.cons lowerDensityCertificate_cellChunk43 (List.Forall₂.cons lowerDensityCertificate_cellChunk44 (List.Forall₂.cons lowerDensityCertificate_cellChunk45 (List.Forall₂.cons lowerDensityCertificate_cellChunk46 (List.Forall₂.cons lowerDensityCertificate_cellChunk47 (List.Forall₂.cons lowerDensityCertificate_cellChunk48 (List.Forall₂.cons lowerDensityCertificate_cellChunk49 (List.Forall₂.cons lowerDensityCertificate_cellChunk50 (List.Forall₂.cons lowerDensityCertificate_cellChunk51 (List.Forall₂.cons lowerDensityCertificate_cellChunk52 (List.Forall₂.cons lowerDensityCertificate_cellChunk53 (List.Forall₂.cons lowerDensityCertificate_cellChunk54 (List.Forall₂.cons lowerDensityCertificate_cellChunk55 (List.Forall₂.cons lowerDensityCertificate_cellChunk56 (List.Forall₂.cons lowerDensityCertificate_cellChunk57 (List.Forall₂.cons lowerDensityCertificate_cellChunk58 (List.Forall₂.cons lowerDensityCertificate_cellChunk59 (List.Forall₂.cons lowerDensityCertificate_cellChunk60 (List.Forall₂.cons lowerDensityCertificate_cellChunk61 (List.Forall₂.cons lowerDensityCertificate_cellChunk62 (List.Forall₂.cons lowerDensityCertificate_cellChunk63 (List.Forall₂.cons lowerDensityCertificate_cellChunk64 (List.Forall₂.cons lowerDensityCertificate_cellChunk65 (List.Forall₂.cons lowerDensityCertificate_cellChunk66 (List.Forall₂.cons lowerDensityCertificate_cellChunk67 (List.Forall₂.cons lowerDensityCertificate_cellChunk68 (List.Forall₂.cons lowerDensityCertificate_cellChunk69 (List.Forall₂.cons lowerDensityCertificate_cellChunk70 (List.Forall₂.cons lowerDensityCertificate_cellChunk71 (List.Forall₂.cons lowerDensityCertificate_cellChunk72 (List.Forall₂.cons lowerDensityCertificate_cellChunk73 (List.Forall₂.cons lowerDensityCertificate_cellChunk74 (List.Forall₂.cons lowerDensityCertificate_cellChunk75 (List.Forall₂.cons lowerDensityCertificate_cellChunk76 (List.Forall₂.cons lowerDensityCertificate_cellChunk77 (List.Forall₂.cons lowerDensityCertificate_cellChunk78 (List.Forall₂.cons lowerDensityCertificate_cellChunk79 (List.Forall₂.cons lowerDensityCertificate_cellChunk80 (List.Forall₂.cons lowerDensityCertificate_cellChunk81 (List.Forall₂.cons lowerDensityCertificate_cellChunk82 (List.Forall₂.cons lowerDensityCertificate_cellChunk83 (List.Forall₂.cons lowerDensityCertificate_cellChunk84 (List.Forall₂.cons lowerDensityCertificate_cellChunk85 (List.Forall₂.cons lowerDensityCertificate_cellChunk86 (List.Forall₂.cons lowerDensityCertificate_cellChunk87 (List.Forall₂.cons lowerDensityCertificate_cellChunk88 (List.Forall₂.cons lowerDensityCertificate_cellChunk89 (List.Forall₂.cons lowerDensityCertificate_cellChunk90 (List.Forall₂.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem lowerDensityCertificate_valid : ArithmeticValid lowerDensityCertificate := by
  apply arithmeticValid_of_chunks
    (lineChunks := lowerDensityCertificateLineChunks)
    (cellChunks := lowerDensityCertificateCellChunks)
    (integrals := lowerDensityCertificateCellIntegrals)
  · rfl
  · rfl
  · exact lowerDensityCertificate_lineChunks
  · exact lowerDensityCertificate_cellChunks
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem lowerDensityCertificate_checked : checkArithmetic lowerDensityCertificate = true :=
  checkArithmetic_complete lowerDensityCertificate_valid

theorem upperDensityCertificate_bound : upperDensityCertificate.bound < (463062 / 1000000 : ℚ) := by
  decide +kernel

theorem lowerDensityCertificate_bound : lowerDensityCertificate.bound < (493890 / 1000000 : ℚ) := by
  decide +kernel

end Erdos197Density.Certificates

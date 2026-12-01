import Erdos197Density.SourceCheck.Upper004
import Erdos197Density.SourceCheck.Upper003
import Erdos197Density.SourceCheck.Lower004
import Erdos197Density.SourceCheck.Lower003
import Erdos197Density.SourceCheck.Single66002
import Erdos197Density.SourceCheck.Single66003
import Erdos197Density.SourceCheck.Single43002
import Erdos197Density.SourceCheck.Single43001

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Certificates.SourceCheck

open Erdos197Density.Rows

theorem upperDensityCertificateSourceChecks : ∀ i, i < 561 → (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) i = true := by
  have hchunks : ∀ block ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] : List ℕ),
      checkRange 561 (block * 16) 16 (checkCertificateSourceLine requiredPriceWitness upperDensityCertificate upperDensitySourceRules) = true := by
    simp only [List.forall_mem_cons, List.forall_mem_nil]
    exact ⟨upperDensityCertificateSourceCheck000, ⟨upperDensityCertificateSourceCheck001, ⟨upperDensityCertificateSourceCheck002, ⟨upperDensityCertificateSourceCheck003, ⟨upperDensityCertificateSourceCheck004, ⟨upperDensityCertificateSourceCheck005, ⟨upperDensityCertificateSourceCheck006, ⟨upperDensityCertificateSourceCheck007, ⟨upperDensityCertificateSourceCheck008, ⟨upperDensityCertificateSourceCheck009, ⟨upperDensityCertificateSourceCheck010, ⟨upperDensityCertificateSourceCheck011, ⟨upperDensityCertificateSourceCheck012, ⟨upperDensityCertificateSourceCheck013, ⟨upperDensityCertificateSourceCheck014, ⟨upperDensityCertificateSourceCheck015, ⟨upperDensityCertificateSourceCheck016, ⟨upperDensityCertificateSourceCheck017, ⟨upperDensityCertificateSourceCheck018, ⟨upperDensityCertificateSourceCheck019, ⟨upperDensityCertificateSourceCheck020, ⟨upperDensityCertificateSourceCheck021, ⟨upperDensityCertificateSourceCheck022, ⟨upperDensityCertificateSourceCheck023, ⟨upperDensityCertificateSourceCheck024, ⟨upperDensityCertificateSourceCheck025, ⟨upperDensityCertificateSourceCheck026, ⟨upperDensityCertificateSourceCheck027, ⟨upperDensityCertificateSourceCheck028, ⟨upperDensityCertificateSourceCheck029, ⟨upperDensityCertificateSourceCheck030, ⟨upperDensityCertificateSourceCheck031, ⟨upperDensityCertificateSourceCheck032, ⟨upperDensityCertificateSourceCheck033, ⟨upperDensityCertificateSourceCheck034, ⟨upperDensityCertificateSourceCheck035, by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hall := rangeChecks_all (length := 561) (step := 16) (blocks := 36)
    (by decide) (by decide) (fun block hb => hchunks block (by
      change block ∈ List.range 36
      exact List.mem_range.mpr hb))
  intro i hi
  exact List.all_eq_true.mp hall i (List.mem_range.mpr hi)

theorem upperDensityCertificateSources_sound
    (hprices : ∀ i, i < requiredPriceWitness.size → (requiredPriceWitness.entry i).Valid) :
    ∀ line ∈ upperDensityCertificate.lines.toList, FiniteLineSound (upperDensityCertificate.budget : ℝ) line := by
  apply certificateSourceLines_sound (rules := upperDensitySourceRules) hprices
  intro i hi
  exact upperDensityCertificateSourceChecks i hi

theorem lowerDensityCertificateSourceChecks : ∀ i, i < 515 → (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) i = true := by
  have hchunks : ∀ block ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] : List ℕ),
      checkRange 515 (block * 16) 16 (checkCertificateSourceLine requiredPriceWitness lowerDensityCertificate lowerDensitySourceRules) = true := by
    simp only [List.forall_mem_cons, List.forall_mem_nil]
    exact ⟨lowerDensityCertificateSourceCheck000, ⟨lowerDensityCertificateSourceCheck001, ⟨lowerDensityCertificateSourceCheck002, ⟨lowerDensityCertificateSourceCheck003, ⟨lowerDensityCertificateSourceCheck004, ⟨lowerDensityCertificateSourceCheck005, ⟨lowerDensityCertificateSourceCheck006, ⟨lowerDensityCertificateSourceCheck007, ⟨lowerDensityCertificateSourceCheck008, ⟨lowerDensityCertificateSourceCheck009, ⟨lowerDensityCertificateSourceCheck010, ⟨lowerDensityCertificateSourceCheck011, ⟨lowerDensityCertificateSourceCheck012, ⟨lowerDensityCertificateSourceCheck013, ⟨lowerDensityCertificateSourceCheck014, ⟨lowerDensityCertificateSourceCheck015, ⟨lowerDensityCertificateSourceCheck016, ⟨lowerDensityCertificateSourceCheck017, ⟨lowerDensityCertificateSourceCheck018, ⟨lowerDensityCertificateSourceCheck019, ⟨lowerDensityCertificateSourceCheck020, ⟨lowerDensityCertificateSourceCheck021, ⟨lowerDensityCertificateSourceCheck022, ⟨lowerDensityCertificateSourceCheck023, ⟨lowerDensityCertificateSourceCheck024, ⟨lowerDensityCertificateSourceCheck025, ⟨lowerDensityCertificateSourceCheck026, ⟨lowerDensityCertificateSourceCheck027, ⟨lowerDensityCertificateSourceCheck028, ⟨lowerDensityCertificateSourceCheck029, ⟨lowerDensityCertificateSourceCheck030, ⟨lowerDensityCertificateSourceCheck031, ⟨lowerDensityCertificateSourceCheck032, by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hall := rangeChecks_all (length := 515) (step := 16) (blocks := 33)
    (by decide) (by decide) (fun block hb => hchunks block (by
      change block ∈ List.range 33
      exact List.mem_range.mpr hb))
  intro i hi
  exact List.all_eq_true.mp hall i (List.mem_range.mpr hi)

theorem lowerDensityCertificateSources_sound
    (hprices : ∀ i, i < requiredPriceWitness.size → (requiredPriceWitness.entry i).Valid) :
    ∀ line ∈ lowerDensityCertificate.lines.toList, FiniteLineSound (lowerDensityCertificate.budget : ℝ) line := by
  apply certificateSourceLines_sound (rules := lowerDensitySourceRules) hprices
  intro i hi
  exact lowerDensityCertificateSourceChecks i hi

theorem single66CertificateSourceChecks : ∀ i, i < 405 → (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) i = true := by
  have hchunks : ∀ block ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] : List ℕ),
      checkRange 405 (block * 16) 16 (checkCertificateSourceLine requiredPriceWitness single66Certificate single66SourceRules) = true := by
    simp only [List.forall_mem_cons, List.forall_mem_nil]
    exact ⟨single66CertificateSourceCheck000, ⟨single66CertificateSourceCheck001, ⟨single66CertificateSourceCheck002, ⟨single66CertificateSourceCheck003, ⟨single66CertificateSourceCheck004, ⟨single66CertificateSourceCheck005, ⟨single66CertificateSourceCheck006, ⟨single66CertificateSourceCheck007, ⟨single66CertificateSourceCheck008, ⟨single66CertificateSourceCheck009, ⟨single66CertificateSourceCheck010, ⟨single66CertificateSourceCheck011, ⟨single66CertificateSourceCheck012, ⟨single66CertificateSourceCheck013, ⟨single66CertificateSourceCheck014, ⟨single66CertificateSourceCheck015, ⟨single66CertificateSourceCheck016, ⟨single66CertificateSourceCheck017, ⟨single66CertificateSourceCheck018, ⟨single66CertificateSourceCheck019, ⟨single66CertificateSourceCheck020, ⟨single66CertificateSourceCheck021, ⟨single66CertificateSourceCheck022, ⟨single66CertificateSourceCheck023, ⟨single66CertificateSourceCheck024, ⟨single66CertificateSourceCheck025, by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hall := rangeChecks_all (length := 405) (step := 16) (blocks := 26)
    (by decide) (by decide) (fun block hb => hchunks block (by
      change block ∈ List.range 26
      exact List.mem_range.mpr hb))
  intro i hi
  exact List.all_eq_true.mp hall i (List.mem_range.mpr hi)

theorem single66CertificateSources_sound
    (hprices : ∀ i, i < requiredPriceWitness.size → (requiredPriceWitness.entry i).Valid) :
    ∀ line ∈ single66Certificate.lines.toList, FiniteLineSound (single66Certificate.budget : ℝ) line := by
  apply certificateSourceLines_sound (rules := single66SourceRules) hprices
  intro i hi
  exact single66CertificateSourceChecks i hi

theorem single43CertificateSourceChecks : ∀ i, i < 337 → (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) i = true := by
  have hchunks : ∀ block ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List ℕ),
      checkRange 337 (block * 16) 16 (checkCertificateSourceLine requiredPriceWitness single43Certificate single43SourceRules) = true := by
    simp only [List.forall_mem_cons, List.forall_mem_nil]
    exact ⟨single43CertificateSourceCheck000, ⟨single43CertificateSourceCheck001, ⟨single43CertificateSourceCheck002, ⟨single43CertificateSourceCheck003, ⟨single43CertificateSourceCheck004, ⟨single43CertificateSourceCheck005, ⟨single43CertificateSourceCheck006, ⟨single43CertificateSourceCheck007, ⟨single43CertificateSourceCheck008, ⟨single43CertificateSourceCheck009, ⟨single43CertificateSourceCheck010, ⟨single43CertificateSourceCheck011, ⟨single43CertificateSourceCheck012, ⟨single43CertificateSourceCheck013, ⟨single43CertificateSourceCheck014, ⟨single43CertificateSourceCheck015, ⟨single43CertificateSourceCheck016, ⟨single43CertificateSourceCheck017, ⟨single43CertificateSourceCheck018, ⟨single43CertificateSourceCheck019, ⟨single43CertificateSourceCheck020, ⟨single43CertificateSourceCheck021, by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hall := rangeChecks_all (length := 337) (step := 16) (blocks := 22)
    (by decide) (by decide) (fun block hb => hchunks block (by
      change block ∈ List.range 22
      exact List.mem_range.mpr hb))
  intro i hi
  exact List.all_eq_true.mp hall i (List.mem_range.mpr hi)

theorem single43CertificateSources_sound
    (hprices : ∀ i, i < requiredPriceWitness.size → (requiredPriceWitness.entry i).Valid) :
    ∀ line ∈ single43Certificate.lines.toList, FiniteLineSound (single43Certificate.budget : ℝ) line := by
  apply certificateSourceLines_sound (rules := single43SourceRules) hprices
  intro i hi
  exact single43CertificateSourceChecks i hi

end Erdos197Density.Certificates.SourceCheck

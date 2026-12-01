import Erdos197Density.CertificateBounds

namespace Erdos197Density.Certificates

def LineEndpointNonneg (line : AffineBound) : Prop :=
  0 ≤ line.constant + line.slope * line.lower ∧ 0 ≤ line.constant + line.slope * line.upper

instance (line : AffineBound) : Decidable (LineEndpointNonneg line) := by
  unfold LineEndpointNonneg
  infer_instance

theorem LineEndpointNonneg.value_nonneg {line : AffineBound} (h : LineEndpointNonneg line)
    {t : ℝ} (ht : t ∈ Set.Icc (line.lower : ℝ) (line.upper : ℝ)) : 0 ≤ line.value t := by
  have hlo : (0 : ℝ) ≤ (line.constant : ℝ) + (line.slope : ℝ) * (line.lower : ℝ) := by exact_mod_cast h.1
  have hhi : (0 : ℝ) ≤ (line.constant : ℝ) + (line.slope : ℝ) * (line.upper : ℝ) := by exact_mod_cast h.2
  unfold AffineBound.value
  by_cases hs : 0 ≤ (line.slope : ℝ)
  · have hh := mul_le_mul_of_nonneg_left ht.1 hs
    linarith
  · have hh := mul_le_mul_of_nonpos_left ht.2 (le_of_not_ge hs)
    linarith

set_option maxRecDepth 100000 in
private theorem upper_nonnegative_chunks :
    ∀ lines ∈ upperDensityCertificateLineChunks, lines.all (fun line => decide (LineEndpointNonneg line)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem lower_nonnegative_chunks :
    ∀ lines ∈ lowerDensityCertificateLineChunks, lines.all (fun line => decide (LineEndpointNonneg line)) = true := by
  decide +kernel

theorem upperDensityCertificate_line_nonnegative :
    ∀ line ∈ upperDensityCertificate.lines.toList, LineEndpointNonneg line := by
  intro line hline
  change line ∈ upperDensityCertificateLineChunks.flatten.toArray.toList at hline
  rw [List.toList_toArray] at hline
  obtain ⟨chunk, hchunk, hmem⟩ := List.mem_flatten.mp hline
  exact of_decide_eq_true (List.all_eq_true.mp (upper_nonnegative_chunks chunk hchunk) line hmem)

theorem lowerDensityCertificate_line_nonnegative :
    ∀ line ∈ lowerDensityCertificate.lines.toList, LineEndpointNonneg line := by
  intro line hline
  change line ∈ lowerDensityCertificateLineChunks.flatten.toArray.toList at hline
  rw [List.toList_toArray] at hline
  obtain ⟨chunk, hchunk, hmem⟩ := List.mem_flatten.mp hline
  exact of_decide_eq_true (List.all_eq_true.mp (lower_nonnegative_chunks chunk hchunk) line hmem)

end Erdos197Density.Certificates

import Erdos197Density.SingleOracle
import Erdos197Density.SingleCertificateCheck.Verified
import Erdos197Density.SourcePrices

namespace Erdos197Density

open Certificates

theorem singleLineSound_of_finiteLineSound {budget : ℝ} {line : AffineBound}
    (h : FiniteLineSound budget line) (hsingle : line.source.isJoint = false) :
    SingleLineSound budget line := by
  intro M hM w hw δ hδ hholes gap hgap hsize hdiv hdom
  simpa only [finiteLineCount, hsingle, Bool.false_eq_true, ite_false] using
    h M hM w hw δ hδ hholes gap hgap hsize hdiv hdom

theorem single66_differenceBound
    (hprices : ∀ line ∈ single66Certificate.lines.toList, SingleLineSound (1 / 66) line) :
    SingleDifferenceBound (1 / 66) (266592 / 1000000) := by
  apply singleDifferenceBound_of_certificate single66Certificate_valid
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      ((Rat.cast_le (K := ℝ)).mpr single66Certificate_bound)
  · exact hprices

theorem single43_differenceBound
    (hprices : ∀ line ∈ single43Certificate.lines.toList, SingleLineSound (1 / 43) line) :
    SingleDifferenceBound (1 / 43) (332288 / 1000000) := by
  apply singleDifferenceBound_of_certificate single43Certificate_valid
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      ((Rat.cast_le (K := ℝ)).mpr single43Certificate_bound)
  · exact hprices

theorem discordanceStatement_of_line_bounds
    (h66 : ∀ line ∈ single66Certificate.lines.toList, SingleLineSound (1 / 66) line)
    (h43 : ∀ line ∈ single43Certificate.lines.toList, SingleLineSound (1 / 43) line) :
    DiscordanceStatement :=
  ⟨single66_differenceBound h66, single43_differenceBound h43⟩

theorem discordanceStatement_of_finite_line_bounds
    (h66 : ∀ line ∈ single66Certificate.lines.toList, FiniteLineSound (1 / 66) line)
    (h43 : ∀ line ∈ single43Certificate.lines.toList, FiniteLineSound (1 / 43) line) :
    DiscordanceStatement :=
  discordanceStatement_of_line_bounds
    (fun line hm => singleLineSound_of_finiteLineSound (h66 line hm)
      (single66Certificate_valid.lines line hm).1)
    (fun line hm => singleLineSound_of_finiteLineSound (h43 line hm)
      (single43Certificate_valid.lines line hm).1)

end Erdos197Density

import Erdos197Density.Rows.CompleteBatch.Inputs
import Erdos197Density.Rows.RequiredChecks.Verified
import Erdos197Density.Rows.ShortReductionChecks.Verified
import Erdos197Density.SingleSourceBounds
import Erdos197Density.JointSourceBounds

/-! The full-row and short-row certificates supply every input to the difference estimates. -/

namespace Erdos197Density

theorem requiredPrices_of_shortRows (hshort : Rows.RequiredShortBoundsValid) :
    ∀ i, i < Rows.requiredPriceWitness.size → (Rows.requiredPriceWitness.entry i).Valid := by
  apply Rows.RequiredChecks.requiredPrices_valid
  intro i
  change Rows.RequiredInputValid i
  by_cases full : i < 1011
  · exact Rows.CompleteBatch.completeInputs i (Nat.zero_le _) full
  by_cases short : i < 2366
  · have bound := Rows.requiredShortInput_valid hshort (i-1011) (by omega)
    simpa only [Rows.RequiredInputValid, show 1011+(i-1011) = i by omega] using bound
  · exact Rows.requiredInputValid_of_ge i (by omega)

theorem discordanceStatement_of_shortRows (hshort : Rows.RequiredShortBoundsValid) :
    DiscordanceStatement :=
  discordanceStatement_of_requiredPrices (requiredPrices_of_shortRows hshort)

theorem jointDifferenceBounds_of_shortRows (hshort : Rows.RequiredShortBoundsValid) :
    JointDifferenceBounds :=
  jointDifferenceBounds_of_requiredPrices (requiredPrices_of_shortRows hshort)

theorem numericBounds_of_shortRows (hshort : Rows.RequiredShortBoundsValid) :
    DiscordanceStatement ∧ JointDifferenceBounds :=
  ⟨discordanceStatement_of_shortRows hshort, jointDifferenceBounds_of_shortRows hshort⟩

theorem numericBounds_of_reducedShortRows (hshort : Rows.ReducedShortBoundsValid) :
    DiscordanceStatement ∧ JointDifferenceBounds :=
  numericBounds_of_shortRows (Rows.ShortReductionChecks.reducedShort_to_required hshort)

end Erdos197Density

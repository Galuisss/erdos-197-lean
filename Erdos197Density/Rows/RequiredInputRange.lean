import Erdos197Density.Rows.RequiredShort
import Erdos197Density.Rows.DP

/-! Validity of the selected base inputs, including the getter's empty default. -/

namespace Erdos197Density.Rows

def RequiredInputValid (index : ℕ) : Prop :=
  BoundForRows (requiredRowInputs index).kind (requiredRowInputs index).gap
    (requiredRowInputs index).length (requiredRowInputs index).holes (requiredRowInputs index).upper

theorem requiredRowInputMeta_zero_of_ge (index : ℕ) (hindex : 2366 ≤ index) :
    requiredRowInputMeta index = 0 := by
  change (if index < 1183 then _ else _) = 0
  rw [ite_eq_right (by omega : ¬ index < 1183)]
  change (if index - 1183 < 591 then _ else _) = 0
  rw [ite_eq_right (by omega : ¬ index - 1183 < 591)]
  change (if index - 1183 - 591 < 296 then _ else _) = 0
  rw [ite_eq_right (by omega : ¬ index - 1183 - 591 < 296)]
  change (if index - 1183 - 591 - 296 < 148 then _ else _) = 0
  rw [ite_eq_right (by omega : ¬ index - 1183 - 591 - 296 < 148)]
  change (if index - 1183 - 591 - 296 - 148 < 148 then _ else 0) = 0
  rw [ite_eq_right (by omega : ¬ index - 1183 - 591 - 296 - 148 < 148)]

theorem requiredInputValid_of_ge (index : ℕ) (hindex : 2366 ≤ index) : RequiredInputValid index := by
  have hz := requiredRowInputMeta_zero_of_ge index hindex
  simpa [RequiredInputValid, requiredRowInputs, hz, trivialWordBound] using trivial_boundForRows .single 0 0 0

end Erdos197Density.Rows

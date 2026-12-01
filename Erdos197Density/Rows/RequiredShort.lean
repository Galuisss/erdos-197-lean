import Erdos197Density.RowData.RequiredRows

/-! The short-row inputs selected by the four final numerical certificates. -/

namespace Erdos197Density.Rows

noncomputable def requiredShortBounds : List BoundEntry :=
  (List.range 1355).map (fun i => requiredRowInputs (1011 + i))

def RequiredShortBoundsValid : Prop :=
  ∀ entry ∈ requiredShortBounds,
    BoundForRows entry.kind entry.gap entry.length entry.holes entry.upper

theorem requiredShortBounds_mem (index : ℕ) (hindex : index < 1355) :
    requiredRowInputs (1011 + index) ∈ requiredShortBounds :=
  List.mem_map.mpr ⟨index, List.mem_range.mpr hindex, rfl⟩

theorem requiredShortInput_valid (hshort : RequiredShortBoundsValid)
    (index : ℕ) (hindex : index < 1355) :
    BoundForRows (requiredRowInputs (1011 + index)).kind (requiredRowInputs (1011 + index)).gap
      (requiredRowInputs (1011 + index)).length (requiredRowInputs (1011 + index)).holes
      (requiredRowInputs (1011 + index)).upper :=
  hshort _ (requiredShortBounds_mem index hindex)

end Erdos197Density.Rows

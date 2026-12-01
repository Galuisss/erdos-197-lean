import Erdos197Density.RowData.ReducedRows

/-! The short-row base remaining after tied automatic recurrence rules. -/

namespace Erdos197Density.Rows

noncomputable def reducedShortBounds : List BoundEntry :=
  (List.range 960).map (fun i => reducedRowInputs (41 + i))

def ReducedShortBoundsValid : Prop :=
  ∀ entry ∈ reducedShortBounds,
    BoundForRows entry.kind entry.gap entry.length entry.holes entry.upper

theorem reducedShortInput_valid (hshort : ReducedShortBoundsValid)
    (index : ℕ) (hindex : index < 960) :
    BoundForRows (reducedRowInputs (41 + index)).kind (reducedRowInputs (41 + index)).gap
      (reducedRowInputs (41 + index)).length (reducedRowInputs (41 + index)).holes
      (reducedRowInputs (41 + index)).upper :=
  hshort _ (List.mem_map.mpr ⟨index, List.mem_range.mpr hindex, rfl⟩)

end Erdos197Density.Rows

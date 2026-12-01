import Erdos197Density.Rows.ReducedShort
import Erdos197Density.Rows.RequiredShort

/-! Recovery of the original short-row inputs from the reduced automatic certificate. -/

namespace Erdos197Density.Rows

noncomputable def checkRestoredShort (index : ℕ) : Bool :=
  let e := requiredRowInputs (1011 + index)
  decide (0 < e.gap ∧ e.gap ≤ 96 ∧ e.length ≤ 384 ∧ e.holes ≤ 20 ∧
    reducedRowBounds.table e.kind e.gap e.length e.holes ≤ e.upper)

theorem shortReduction_sound
    (hrows : ∀ kind q n h, 0 < q → q ≤ 96 → n ≤ 384 → h ≤ 20 →
      BoundForRows kind q n h (reducedRowBounds.table kind q n h))
    (hchecks : ∀ i, i < 1355 → checkRestoredShort i = true) :
    RequiredShortBoundsValid := by
  intro entry hentry
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hentry
  have hc := of_decide_eq_true (hchecks i (List.mem_range.mp hi))
  obtain ⟨hq, hqmax, hn, hh, hu⟩ := hc
  exact boundForRows_mono (hrows _ _ _ _ hq hqmax hn hh) hu

end Erdos197Density.Rows

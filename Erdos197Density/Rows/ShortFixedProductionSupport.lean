import Erdos197Density.Rows.ShortMasks

/-! Indexed assembly of a complete family of fixed-mask bounds. -/

namespace Erdos197Density.Rows

theorem shortMaskIndices_boundForRows {kind : ScoreKind} {n h q upper : ℕ}
    (hc : ∀ index : Fin (holeMasks n h).length,
      ShortFixedSemanticBound kind n q upper ((holeMasks n h).getD index.val 0)) :
    BoundForRows kind q n h upper := by
  apply holeMasks_boundForRows
  intro mask hmask
  obtain ⟨index, hindex, heq⟩ := List.mem_iff_getElem.mp hmask
  have hbound := hc ⟨index, hindex⟩
  change ShortFixedSemanticBound kind n q upper ((holeMasks n h).getD index 0) at hbound
  rw [List.getD_eq_getElem _ _ hindex, heq] at hbound
  exact hbound

end Erdos197Density.Rows

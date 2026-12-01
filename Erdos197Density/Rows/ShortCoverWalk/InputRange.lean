import Erdos197Density.Rows.ReducedShort

namespace Erdos197Density.Rows

/-- A contiguous part of the actual reduced table, indexed from its 41 complete-row entries. -/
def ShortInputRange (start count : ℕ) : Prop :=
  ∀ i, start ≤ i → i < start + count →
    let r := reducedRowInputs (41+i)
    BoundForRows r.kind r.gap r.length r.holes r.upper

theorem ShortInputRange.one (i : ℕ)
    (v : let r := reducedRowInputs (41+i); BoundForRows r.kind r.gap r.length r.holes r.upper) :
    ShortInputRange i 1 := by
  intro j lo hi
  obtain rfl : j=i := by omega
  exact v

theorem ShortInputRange.join {a l r : ℕ} (left : ShortInputRange a l)
    (right : ShortInputRange (a+l) r) : ShortInputRange a (l+r) := by
  intro i lo hi
  by_cases h : i<a+l
  · exact left i lo h
  · exact right i (by omega) (by omega)

theorem ShortInputRange.complete (all : ShortInputRange 0 960) : ReducedShortBoundsValid := by
  intro e mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  exact all i (Nat.zero_le _) (List.mem_range.mp hi)

end Erdos197Density.Rows

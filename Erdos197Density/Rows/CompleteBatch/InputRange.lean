import Erdos197Density.Rows.CompleteBatch.Bounds
import Erdos197Density.Rows.RequiredInputRange

namespace Erdos197Density.Rows.CompleteBatch

def Range (start size : ℕ) := ∀ i, start ≤ i → i < start+size → RequiredInputValid i

theorem Range.one (i : ℕ) (h : RequiredInputValid i) : Range i 1 := by
  intro j lo hi
  obtain rfl : j=i := by omega
  exact h

theorem Range.join {a n m : ℕ} (left : Range a n) (right : Range (a+n) m) : Range a (n+m) := by
  intro i lo hi
  by_cases early : i<a+n
  · exact left _ lo early
  · exact right _ (by omega) (by omega)

end Erdos197Density.Rows.CompleteBatch

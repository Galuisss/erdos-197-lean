import Erdos197Density.Basic

/-! The finite residue transition induced by the two old anchors. -/

namespace Erdos197Density

open scoped BigOperators

def BinaryStationary (q : ℕ) [NeZero q] (anchor : ZMod q) (mass : ZMod q → ℝ) : Prop :=
  ∀ t : ZMod q, mass t = ∑ r : ZMod q,
    ((if 2 * r - anchor = t then mass r else 0) +
      (if 2 * r - anchor - 1 = t then mass r else 0)) / 2

end Erdos197Density

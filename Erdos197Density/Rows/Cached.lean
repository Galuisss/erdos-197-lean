import Erdos197Density.Rows.Generator

/-! A shared table of earlier row lengths for executable generation. -/

namespace Erdos197Density.Rows

def cachedNext : ℕ → List (List ℕ) → List ℕ
  | 0, _ => [0, 1]
  | n + 1, previous => extendWords n (previous.getD (n + 1) [])
      (previous.getD ((n + 3) / 2) []) (previous.getD ((n + 2) / 2) [])

def cachedTable : ℕ → List (List ℕ)
  | 0 => [[0]]
  | n + 1 =>
      let previous := cachedTable n
      previous ++ [cachedNext n previous]

theorem cachedTable_length (n : ℕ) : (cachedTable n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cachedTable, ih]

theorem cachedTable_getD (n : ℕ) :
    ∀ k, k ≤ n → (cachedTable n).getD k [] = retainedWords k := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst k
    simp [cachedTable, retainedWords]
  | succ n ih =>
    intro k hk
    rw [cachedTable]
    by_cases hold : k ≤ n
    · rw [List.getD_append _ _ _ _ (by rw [cachedTable_length]; omega)]
      exact ih k hold
    · have hkEq : k = n + 1 := by omega
      subst k
      rw [List.getD_append_right _ _ _ _ (by rw [cachedTable_length])]
      simp only [cachedTable_length, Nat.sub_self, List.getD_cons_zero]
      cases n with
      | zero => simp [cachedNext, retainedWords]
      | succ n =>
        simp only [cachedNext]
        rw [ih _ (by omega), ih _ (by omega), ih _ (by omega), retainedWords]

def cachedWords (n : ℕ) : List ℕ := (cachedTable n).getD n []

theorem cachedWords_eq (n : ℕ) : cachedWords n = retainedWords n :=
  cachedTable_getD n n le_rfl

theorem RealizableWord.mem_cached {length word : ℕ} (hw : RealizableWord length word) :
    word ∈ cachedWords length := by
  rw [cachedWords_eq]
  exact hw.mem_retained

end Erdos197Density.Rows

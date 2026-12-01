import Erdos197Density.Rows.DP

/-! Checked witnesses for one arbitrary-row dynamic-programming entry. -/

namespace Erdos197Density.Rows

open scoped BigOperators

inductive RowBoundRule where
  | input (index : ℕ)
  | trivial
  | split (starts : ℕ)
  | firstHole
  | residue (modulus : ℕ) (budget : ℕ → ℕ → ℕ)

def PriorBounds (table : RowBoundTable) (kind : ScoreKind) (gap length cap : ℕ) : Prop :=
  ∀ q n h, 0 < q → n ≤ length → h ≤ cap →
    (q < gap ∨ q = gap ∧ n < length) → BoundForRows kind q n h (table kind q n h)

def checkResidueBudget (table : RowBoundTable) (kind : ScoreKind)
    (gap length cap modulus : ℕ) (budget : ℕ → ℕ → ℕ) : Bool :=
  (List.range modulus).all fun i => (List.range (cap + 1)).all fun previous =>
    (List.range (cap + 1)).all fun current => decide
      ((previous ≤ ∑ residue ∈ Finset.range i, residueLength length modulus residue) ∧
        current ≤ residueLength length modulus i ∧ previous + current ≤ cap →
        budget i previous + table kind (gap / modulus) (residueLength length modulus i) current ≤
          budget (i + 1) (previous + current))

def checkRowRule (table : RowBoundTable) (inputs : ℕ → BoundEntry)
    (generic : ScoreKind → ℕ → ℕ → ℕ) (kind : ScoreKind) (gap length holes : ℕ)
    (rule : RowBoundRule) : Bool :=
  let upper := table kind gap length holes
  match rule with
  | .input index =>
      let entry := inputs index
      decide (entry.kind = kind ∧ entry.gap = gap ∧ entry.length = length ∧
        entry.holes = holes ∧ entry.upper ≤ upper)
  | .trivial => decide (generic kind gap length ≤ upper)
  | .split starts => decide (kind = .single ∧ holes = 0 ∧ 0 < starts ∧ gap + starts < length ∧
      table kind gap (gap + starts) 0 + table kind gap (length - starts) 0 ≤ upper)
  | .firstHole => decide (0 < holes) &&
      (List.range (length - holes + 1)).all fun position => decide
        (table kind gap position 0 + table kind gap (length - position - 1) (holes - 1) +
          holeCrossCost kind length position gap - holePenalty kind length position gap ≤ upper)
  | .residue modulus budget => decide (1 < modulus ∧ gap % modulus = 0) &&
      checkResidueBudget table kind gap length holes modulus budget &&
        decide (budget modulus holes ≤ upper)

theorem checkResidueBudget_sound {table : RowBoundTable} {kind : ScoreKind}
    {gap length cap modulus : ℕ} {budget : ℕ → ℕ → ℕ}
    (h : checkResidueBudget table kind gap length cap modulus budget = true) :
    ∀ i, i < modulus → ∀ previous current,
      previous ≤ ∑ residue ∈ Finset.range i, residueLength length modulus residue →
      current ≤ residueLength length modulus i → previous + current ≤ cap →
      budget i previous + table kind (gap / modulus) (residueLength length modulus i) current ≤
        budget (i + 1) (previous + current) := by
  intro i hi previous current hp hc ht
  have h₁ := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  have h₂ := List.all_eq_true.mp h₁ previous (List.mem_range.mpr (by omega))
  have h₃ := List.all_eq_true.mp h₂ current (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h₃ ⟨hp, hc, ht⟩

theorem checkRowRule_sound {table : RowBoundTable} {inputs : ℕ → BoundEntry}
    {generic : ScoreKind → ℕ → ℕ → ℕ} {kind : ScoreKind} {gap length holes cap : ℕ}
    {rule : RowBoundRule} (hgap : 0 < gap) (hholes : holes ≤ cap)
    (hinputs : ∀ i, BoundForRows (inputs i).kind (inputs i).gap (inputs i).length
      (inputs i).holes (inputs i).upper)
    (hgeneric : ∀ k q n h, 0 < q → BoundForRows k q n h (generic k q n))
    (hprior : PriorBounds table kind gap length cap)
    (hcheck : checkRowRule table inputs generic kind gap length holes rule = true) :
    BoundForRows kind gap length holes (table kind gap length holes) := by
  cases rule with
  | input index =>
    obtain ⟨hk, hq, hn, hh, hu⟩ := of_decide_eq_true hcheck
    have hb := hinputs index
    rw [hk, hq, hn, hh] at hb
    exact boundForRows_mono hb hu
  | trivial => exact boundForRows_mono (hgeneric kind gap length holes hgap) (of_decide_eq_true hcheck)
  | split starts =>
    obtain ⟨hk, hh, hs, hl, hu⟩ := of_decide_eq_true hcheck
    subst kind
    subst holes
    apply complete_split_rule_valid (table := fun size => table .single gap size 0) hs hl.le _ _ hu
    · exact hprior gap (gap + starts) 0 hgap hl.le (by omega) (Or.inr ⟨rfl, hl⟩)
    · exact hprior gap (length - starts) 0 hgap (by omega) (by omega) (Or.inr ⟨rfl, by omega⟩)
  | firstHole =>
    have hc := Bool.and_eq_true_iff.mp hcheck
    have hh : 0 < holes := of_decide_eq_true hc.1
    apply firstHole_rule_valid hgap hh
    · intro size hs
      exact hprior gap size 0 hgap hs.le (by omega) (Or.inr ⟨rfl, hs⟩)
    · intro size hs
      exact hprior gap size (holes - 1) hgap hs.le (by omega) (Or.inr ⟨rfl, hs⟩)
    · intro position hp
      exact of_decide_eq_true (List.all_eq_true.mp hc.2 position (List.mem_range.mpr (by omega)))
  | residue modulus budget =>
    obtain ⟨hc, hu⟩ := Bool.and_eq_true_iff.mp hcheck
    obtain ⟨hd, hb⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hm, hdiv⟩ := of_decide_eq_true hd
    have hmpos : 0 < modulus := by omega
    have hqeq : modulus * (gap / modulus) = gap := by
      have he := Nat.mod_add_div gap modulus
      simpa only [hdiv, Nat.zero_add] using he
    have hqpos : 0 < (gap / modulus : ℕ) :=
      Nat.div_pos (Nat.le_of_dvd hgap (Nat.dvd_of_mod_eq_zero hdiv)) hmpos
    have hqlt : gap / modulus < gap := Nat.div_lt_self hgap hm
    have hupper (residue : ℕ) (hr : residue < modulus) (h : ℕ)
        (_hlen : h ≤ residueLength length modulus residue) (hh : h ≤ holes) :
        BoundForRows kind (gap / modulus) (residueLength length modulus residue) h
          (table kind (gap / modulus) (residueLength length modulus residue) h) := by
      have hlength : residueLength length modulus residue ≤ length := by
        have hs := Finset.single_le_sum (f := residueLength length modulus)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr)
        rw [residueLength_sum length modulus hmpos] at hs
        exact hs
      exact hprior _ _ _ hqpos hlength (hh.trans hholes) (Or.inl hqlt)
    have hvalid := residue_budget_bound_valid hmpos (le_refl holes)
      (table kind (gap / modulus)) budget hupper (checkResidueBudget_sound hb)
    rw [hqeq] at hvalid
    exact boundForRows_mono hvalid (of_decide_eq_true hu)

theorem rowDP_valid {table : RowBoundTable} {inputs : ℕ → BoundEntry}
    {generic : ScoreKind → ℕ → ℕ → ℕ} {kind : ScoreKind} {maxGap maxLength cap : ℕ}
    (rules : ℕ → ℕ → ℕ → RowBoundRule)
    (hinputs : ∀ i, BoundForRows (inputs i).kind (inputs i).gap (inputs i).length
      (inputs i).holes (inputs i).upper)
    (hgeneric : ∀ k q n h, 0 < q → BoundForRows k q n h (generic k q n))
    (hcheck : ∀ q, 0 < q → q ≤ maxGap → ∀ n, n ≤ maxLength → ∀ h, h ≤ cap → h ≤ n →
      checkRowRule table inputs generic kind q n h (rules q n h) = true) :
    ∀ q, 0 < q → q ≤ maxGap → ∀ n, n ≤ maxLength → ∀ h, h ≤ cap →
      BoundForRows kind q n h (table kind q n h) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ihq =>
    intro hq hqmax n
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      intro hnmax h hhcap
      by_cases hh : h ≤ n
      · apply checkRowRule_sound hq hhcap hinputs hgeneric _
          (hcheck q hq hqmax n hnmax h hhcap hh)
        intro q' n' h' hq' hn' hh' hearlier
        rcases hearlier with hless | ⟨heq, hnless⟩
        · exact ihq q' hless hq' (by omega) n' (hn'.trans hnmax) h' hh'
        · subst q'
          exact ihn n' hnless (hn'.trans hnmax) h' hh'
      · intro w _ hcount
        have hle := indexHoleCount_le_length w n
        omega

end Erdos197Density.Rows

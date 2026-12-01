import Erdos197Density.CertificateCheck

/-! The finite path-cover inequality underlying the joint certificates. -/

namespace Erdos197Density.Certificates

open scoped BigOperators

def termValue (levels : ℕ) (x : ℕ → ℝ) (term : CoverTerm) : ℝ :=
  ∑ level : Fin levels, if covers term level.val then x level.val else 0

/-- Covering every nonnegative summand bounds the total, including overlapping covers. -/
theorem covered_sum_le {certificate : Certificate} {cell : CertificateCell}
    (hvalid : CellCoverValid certificate cell) (x : ℕ → ℝ) (hx : ∀ k, 0 ≤ x k) :
    (∑ level : Fin certificate.levels, x level.val) ≤
      (cell.cover.map (termValue certificate.levels x)).sum := by
  have hlevel (level : Fin certificate.levels) :
      x level.val ≤ ∑ i : Fin cell.cover.length,
        if covers (cell.cover.get i) level.val then x level.val else 0 := by
    obtain ⟨term, hterm, hc⟩ := List.any_eq_true.mp (hvalid.2.1 level)
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hterm
    have hnonneg : ∀ i : Fin cell.cover.length,
        0 ≤ if covers (cell.cover.get i) level.val then x level.val else 0 := by
      intro j
      split_ifs <;> simp [hx]
    have hsingle := Finset.single_le_sum (s := Finset.univ) (fun i _ => hnonneg i)
      (Finset.mem_univ i)
    have hci : covers (cell.cover.get i) level.val = true := by rw [hi]; exact hc
    rw [ite_eq_left hci] at hsingle
    exact hsingle
  calc
    _ ≤ ∑ level : Fin certificate.levels, ∑ i : Fin cell.cover.length,
        if covers (cell.cover.get i) level.val then x level.val else 0 :=
      Finset.sum_le_sum (fun level _ => hlevel level)
    _ = ∑ i : Fin cell.cover.length, termValue certificate.levels x (cell.cover.get i) := by
      rw [Finset.sum_comm]
      rfl
    _ = (cell.cover.map (termValue certificate.levels x)).sum := by
      rw [← List.sum_ofFn]
      change (List.ofFn ((termValue certificate.levels x) ∘ cell.cover.get)).sum = _
      rw [← List.map_ofFn, List.ofFn_get]

private theorem sum_select (levels a : ℕ) (ha : a < levels) (x : ℕ → ℝ) :
    (∑ k : Fin levels, if k.val = a then x k.val else 0) = x a := by
  rw [Fintype.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro k hk
    have hka : k.val ≠ a := fun he => hk (Fin.ext he)
    simp [hka]

theorem termValue_formula (levels : ℕ) (x : ℕ → ℝ) (term : CoverTerm)
    (hlt : term.level < levels) (hpositive : term.joint = true → 0 < term.level) :
    termValue levels x term =
      if term.joint then x term.level + x (term.level - 1) else x term.level := by
  by_cases hj : term.joint = true
  · have hpos := hpositive hj
    have hprev : term.level - 1 < levels := by omega
    have hterm (k : Fin levels) :
        (if covers term k.val then x k.val else 0) =
          (if k.val = term.level then x k.val else 0) +
            (if k.val = term.level - 1 then x k.val else 0) := by
      have hsub : k.val + 1 = term.level ↔ k.val = term.level - 1 := by omega
      simp only [covers, hj, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, hsub]
      have hne : term.level ≠ term.level - 1 := by omega
      by_cases h₀ : k.val = term.level <;> by_cases h₁ : k.val = term.level - 1
      · omega
      · simp [h₀, hne]
      · simp [h₁, hne.symm]
      · simp [h₀, h₁]
    simp only [termValue, hterm, Finset.sum_add_distrib, hj, ↓reduceIte]
    rw [sum_select levels term.level hlt, sum_select levels (term.level - 1) hprev]
  · have hj' : term.joint = false := Bool.eq_false_iff.mpr hj
    simp only [termValue, covers, hj', Bool.false_and, Bool.or_false, decide_eq_true_eq,
      Bool.false_eq_true, ↓reduceIte]
    exact sum_select levels term.level hlt x

theorem cell_cover_affine_bound {certificate : Certificate} {cell : CertificateCell}
    (hvalid : CellCoverValid certificate cell) (x : ℕ → ℝ) (hx : ∀ k, 0 ≤ x k)
    (s : ℝ)
    (hterms : ∀ term ∈ cell.cover, termValue certificate.levels x term ≤
      (termConstant certificate term : ℝ) + (termSlope certificate term : ℝ) * s) :
    (∑ level : Fin certificate.levels, x level.val) ≤
      (cell.constant : ℝ) + (cell.slope : ℝ) * s := by
  have hcast (f : CoverTerm → ℚ) :
      (cell.cover.map (fun term => (f term : ℝ))).sum = ((cell.cover.map f).sum : ℚ) := by
    induction cell.cover with
    | nil => simp
    | cons head tail ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih]
  calc
    _ ≤ (cell.cover.map (termValue certificate.levels x)).sum := covered_sum_le hvalid x hx
    _ ≤ (cell.cover.map (fun term =>
        (termConstant certificate term : ℝ) + (termSlope certificate term : ℝ) * s)).sum :=
      List.sum_le_sum hterms
    _ = (cell.constant : ℝ) + (cell.slope : ℝ) * s := by
      rw [List.sum_map_add, List.sum_map_mul_right, hcast, hcast,
        hvalid.2.2.2.2.1, hvalid.2.2.2.2.2]

noncomputable def dyadicValue (f : ℝ → ℝ) (s : ℝ) (level : ℕ) : ℝ :=
  f (s / (2 : ℝ) ^ level) / (2 : ℝ) ^ level

theorem dyadicValue_nonneg {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (s : ℝ) (level : ℕ) :
    0 ≤ dyadicValue f s level :=
  div_nonneg (hf _) (by positivity)

/-- The omitted dyadic levels have the tail budget used by the certificates. -/
theorem dyadic_tail_bound {f : ℝ → ℝ} (hf : ∀ t, f t ≤ 1) (s : ℝ) (level count : ℕ) :
    (∑ j ∈ Finset.range count, dyadicValue f s (level + j)) ≤ 2 / (2 : ℝ) ^ level := by
  calc
    _ ≤ ∑ j ∈ Finset.range count, 1 / (2 : ℝ) ^ (level + j) := by
      apply Finset.sum_le_sum
      intro j _
      exact div_le_div_of_nonneg_right (hf _) (by positivity)
    _ = (1 / (2 : ℝ) ^ level) * ∑ j ∈ Finset.range count, (1 / (2 : ℝ)) ^ j := by
      simp only [pow_add, one_div, mul_inv_rev, mul_comm, inv_pow, Finset.mul_sum]
    _ ≤ (1 / (2 : ℝ) ^ level) * 2 :=
      mul_le_mul_of_nonneg_left (sum_geometric_two_le count) (by positivity)
    _ = 2 / (2 : ℝ) ^ level := by ring

theorem dyadic_tail_eq (level : ℕ) (hlevel : 0 < level) :
    2 / (2 : ℝ) ^ level = 1 / (2 : ℝ) ^ (level - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : level ≠ 0)
  simp only [Nat.succ_sub_one, pow_succ]
  field_simp


end Erdos197Density.Certificates

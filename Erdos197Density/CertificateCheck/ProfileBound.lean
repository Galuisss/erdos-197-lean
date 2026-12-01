import Erdos197Density.CertificateCheck.Integral

namespace Erdos197Density.Certificates

open Filter MeasureTheory
open scoped Topology

private theorem ae_comp_div {p : ℝ} (hp : p ≠ 0) {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume, P t) : ∀ᵐ s ∂volume, P (s / p) := by
  rw [ae_iff] at h ⊢
  have he := Real.volume_preimage_mul_left (a := p⁻¹) (inv_ne_zero hp) {t | ¬ P t}
  rw [h, mul_zero] at he
  simpa only [Set.preimage_ofPred_eq, div_eq_mul_inv, mul_comm] using he

private theorem termValue_affine_bound_of_line {certificate : Certificate}
    {f : ℝ → ℝ} {term : CoverTerm} {line : AffineBound}
    (hindex : certificate.lines[term.lineIndex]? = some line)
    (hlt : term.level < certificate.levels) (hpositive : term.joint = true → 0 < term.level)
    (hsource : line.source.isJoint = term.joint) (s : ℝ)
    (hbound : if line.source.isJoint then
      f (s / (2 : ℝ) ^ term.level) + 2 * f (2 * (s / (2 : ℝ) ^ term.level)) ≤
        line.value (s / (2 : ℝ) ^ term.level) / 2
      else f (s / (2 : ℝ) ^ term.level) ≤ line.value (s / (2 : ℝ) ^ term.level)) :
    termValue certificate.levels (dyadicValue f s) term ≤
      (termConstant certificate term : ℝ) + (termSlope certificate term : ℝ) * s := by
  rw [termValue_formula _ _ _ hlt hpositive]
  rw [hsource] at hbound
  cases hj : term.joint
  · simp only [hj, Bool.false_eq_true, ite_false] at hbound ⊢
    have heq : (termConstant certificate term : ℝ) + (termSlope certificate term : ℝ) * s =
        line.value (s / (2 : ℝ) ^ term.level) / (2 : ℝ) ^ term.level := by
      simp only [termConstant, termSlope, hindex, Option.map_some, Option.getD_some, hj,
        Bool.false_eq_true, ite_false, Nat.add_zero, AffineBound.value]
      push_cast
      rw [show 2 * term.level = term.level * 2 by omega, pow_mul]
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right hbound (by positivity)
  · simp only [hj, ite_true] at hbound ⊢
    have hpos := hpositive hj
    have hpow : (2 : ℝ) ^ term.level = 2 * (2 : ℝ) ^ (term.level - 1) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : term.level ≠ 0)
      rw [hk]
      simp only [Nat.succ_sub_one, pow_succ, mul_comm]
    have harg : s / (2 : ℝ) ^ (term.level - 1) = 2 * (s / (2 : ℝ) ^ term.level) := by
      rw [hpow]
      field_simp
    have hvalue : dyadicValue f s term.level + dyadicValue f s (term.level - 1) =
        (f (s / (2 : ℝ) ^ term.level) + 2 * f (2 * (s / (2 : ℝ) ^ term.level))) /
          (2 : ℝ) ^ term.level := by
      unfold dyadicValue
      rw [harg, hpow]
      field_simp
    have heq : (termConstant certificate term : ℝ) + (termSlope certificate term : ℝ) * s =
        (line.value (s / (2 : ℝ) ^ term.level) / 2) / (2 : ℝ) ^ term.level := by
      simp only [termConstant, termSlope, hindex, Option.map_some, Option.getD_some, hj,
        ite_true, AffineBound.value]
      push_cast
      rw [show 2 * term.level + 1 = term.level * 2 + 1 by omega]
      simp only [pow_add, pow_mul, pow_one]
      ring
    rw [hvalue, heq]
    exact div_le_div_of_nonneg_right hbound (by positivity)

end Erdos197Density.Certificates

namespace Erdos197Density.Certificates

open Filter MeasureTheory
open scoped Topology

/-- Each certified line bounds the dyadic summand or adjacent pair selected by its cover term. -/
theorem CertificateProfileBounds.term_bound {certificate : Certificate} {f : ℝ → ℝ}
    (hf : CertificateProfileBounds certificate f) {cell : CertificateCell}
    {term : CoverTerm} (hvalid : TermDomainValid certificate cell term) :
    ∀ᵐ s ∂volume.restrict (Set.Icc (cell.lower : ℝ) (cell.upper : ℝ)),
      termValue certificate.levels (dyadicValue f s) term ≤
        (termConstant certificate term : ℝ) + (termSlope certificate term : ℝ) * s := by
  cases hindex : certificate.lines[term.lineIndex]? with
  | none => simp only [TermDomainValid, hindex] at hvalid
  | some line =>
    have hdom := hvalid
    simp only [TermDomainValid, hindex] at hdom
    obtain ⟨hlt, hpositive, hsource, hlower, hupper⟩ := hdom
    have hline := hf.line_bound line (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hindex))
    have hglobal := (ae_restrict_iff' measurableSet_Icc).mp hline
    have hpulled := ae_comp_div (show (2 : ℝ) ^ term.level ≠ 0 by positivity) hglobal
    filter_upwards [ae_restrict_of_ae hpulled, ae_restrict_mem measurableSet_Icc] with s hs hscell
    have hlow : (line.lower : ℝ) ≤ (cell.lower : ℝ) / (2 : ℝ) ^ term.level := by exact_mod_cast hlower
    have hhigh : (cell.upper : ℝ) / (2 : ℝ) ^ term.level ≤ (line.upper : ℝ) := by exact_mod_cast hupper
    have hmember : s / (2 : ℝ) ^ term.level ∈ Set.Icc (line.lower : ℝ) (line.upper : ℝ) :=
      ⟨hlow.trans (div_le_div_of_nonneg_right hscell.1 (by positivity)),
        (div_le_div_of_nonneg_right hscell.2 (by positivity)).trans hhigh⟩
    exact termValue_affine_bound_of_line hindex hlt hpositive hsource s (hs hmember)

/-- The finite covering check supplies the claimed affine bound on the whole dyadic prefix. -/
theorem CertificateProfileBounds.cell_bound {certificate : Certificate} {f : ℝ → ℝ}
    (hf : CertificateProfileBounds certificate f) {cell : CertificateCell}
    (hvalid : CellCoverValid certificate cell) :
    ∀ᵐ s ∂volume.restrict (Set.Icc (cell.lower : ℝ) (cell.upper : ℝ)),
      (∑ level : Fin certificate.levels, dyadicValue f s level.val) ≤
        (cell.constant : ℝ) + (cell.slope : ℝ) * s := by
  have hterms : ∀ᵐ s ∂volume.restrict (Set.Icc (cell.lower : ℝ) (cell.upper : ℝ)),
      ∀ term ∈ cell.cover.toFinset,
        termValue certificate.levels (dyadicValue f s) term ≤
          (termConstant certificate term : ℝ) + (termSlope certificate term : ℝ) * s := by
    apply (Finset.eventually_all _).mpr
    intro term hterm
    exact hf.term_bound (hvalid.1 term (List.mem_toFinset.mp hterm))
  filter_upwards [hterms] with s hs
  exact cell_cover_affine_bound hvalid (dyadicValue f s) (dyadicValue_nonneg hf.nonneg s) s
    (fun term hterm => hs term (List.mem_toFinset.mpr hterm))

end Erdos197Density.Certificates

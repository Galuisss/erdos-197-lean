import Erdos197Density.WindowResidues
import Erdos197Density.BinaryMixing

/-! The finite residue transition forced by the two anchor reflections. -/

namespace Erdos197Density

open scoped BigOperators

def residueDensity (b : ∀ q : ℕ, Fin q → ℝ) (q : ℕ) [NeZero q] (r : ZMod q) : ℝ :=
  b q ((ZMod.finEquiv q).symm r)

private theorem finEquiv_natCast {n : ℕ} [NeZero n] (r : Fin n) :
    ZMod.finEquiv n r = (r.val : ZMod n) := by
  cases n with
  | zero => exact Fin.elim0 r
  | succ n => exact (ZMod.natCast_zmod_val (n := n + 1) r).symm

theorem residueDensity_eq_val (b : ∀ q : ℕ, Fin q → ℝ) (q : ℕ) [NeZero q] (r : ZMod q) :
    residueDensity b q r = b q ⟨r.val, ZMod.val_lt r⟩ := by
  unfold residueDensity
  congr 1
  apply (ZMod.finEquiv q).injective
  simp only [RingEquiv.apply_symm_apply, finEquiv_natCast, ZMod.natCast_zmod_val]

@[simp] theorem residueDensity_natCastFin (b : ∀ q : ℕ, Fin q → ℝ) (q : ℕ) [NeZero q] (r : Fin q) :
    residueDensity b q (r.val : ZMod q) = b q r := by
  rw [← finEquiv_natCast r]
  simp only [residueDensity, RingEquiv.symm_apply_apply]

private def reflectedResidueEquiv (q : ℕ) [NeZero q] (anchor : ZMod (q * 2)) :
    Fin q × Fin 2 ≃ ZMod (q * 2) :=
  (((Equiv.prodCongr (Equiv.refl (Fin q)) Fin.revPerm).trans finProdFinEquiv).trans
    (ZMod.finEquiv (q * 2)).toEquiv).trans (Equiv.subRight (anchor + 1))

private def refinementResidueEquiv (q : ℕ) [NeZero q] : Fin q × Fin 2 ≃ ZMod (q * 2) :=
  (((Equiv.prodComm (Fin q) (Fin 2)).trans finProdFinEquiv).trans
    (finCongr (Nat.mul_comm 2 q))).trans (ZMod.finEquiv (q * 2)).toEquiv

private theorem reflectedResidueEquiv_zero (q : ℕ) [NeZero q] (anchor : ZMod (q * 2)) (r : Fin q) :
    reflectedResidueEquiv q anchor (r, 0) = 2 * (r.val : ZMod (q * 2)) - anchor := by
  simp [reflectedResidueEquiv, finProdFinEquiv, finEquiv_natCast, Fin.revPerm]
  ring

private theorem reflectedResidueEquiv_one (q : ℕ) [NeZero q] (anchor : ZMod (q * 2)) (r : Fin q) :
    reflectedResidueEquiv q anchor (r, 1) = 2 * (r.val : ZMod (q * 2)) - anchor - 1 := by
  simp [reflectedResidueEquiv, finProdFinEquiv, finEquiv_natCast, Fin.revPerm]
  ring

private theorem refinementResidueEquiv_apply (q : ℕ) [NeZero q] (r : Fin q) (j : Fin 2) :
    refinementResidueEquiv q (r, j) = (r.val : ZMod (q * 2)) + q * j.val := by
  simp [refinementResidueEquiv, finProdFinEquiv, finEquiv_natCast]

private theorem refinement_residue_sum (q : ℕ) [NeZero q] (C : ZMod (q * 2) → ℝ) :
    (∑ r : Fin q, (C (r.val : ZMod (q * 2)) + C ((r.val : ZMod (q * 2)) + q))) =
      ∑ t : ZMod (q * 2), C t := by
  have hh := (refinementResidueEquiv q).sum_comp C
  simpa only [Fintype.sum_prod_type, Fin.sum_univ_two, refinementResidueEquiv_apply,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, add_zero, mul_one] using hh

private def residueProjection (q : ℕ) [NeZero q] : ZMod (q * 2) →+* ZMod q :=
  ZMod.castHom (dvd_mul_right q 2) (ZMod q)

private theorem refinementResidueEquiv_projection (q : ℕ) [NeZero q] (r : Fin q) (j : Fin 2) :
    residueProjection q (refinementResidueEquiv q (r, j)) = ZMod.finEquiv q r := by
  rw [refinementResidueEquiv_apply]
  simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero,
    finEquiv_natCast]

private theorem reflectedResidueEquiv_projection_zero (q : ℕ) [NeZero q]
    (anchor : ZMod (q * 2)) (r : Fin q) :
    residueProjection q (reflectedResidueEquiv q anchor (r, 0)) =
      2 * ZMod.finEquiv q r - residueProjection q anchor := by
  rw [reflectedResidueEquiv_zero]
  simp only [map_sub, map_mul, map_ofNat, map_natCast, finEquiv_natCast]

private theorem reflectedResidueEquiv_projection_one (q : ℕ) [NeZero q]
    (anchor : ZMod (q * 2)) (r : Fin q) :
    residueProjection q (reflectedResidueEquiv q anchor (r, 1)) =
      2 * ZMod.finEquiv q r - residueProjection q anchor - 1 := by
  rw [reflectedResidueEquiv_one]
  simp only [map_sub, map_mul, map_ofNat, map_one, map_natCast, finEquiv_natCast]

theorem reflected_residue_equalities (q : ℕ) [NeZero q] (anchor : ZMod (q * 2))
    (B : Fin q → ℝ) (C : ZMod (q * 2) → ℝ)
    (hcompat : ∀ r : Fin q, 2 * B r = C (r.val : ZMod (q * 2)) + C ((r.val : ZMod (q * 2)) + q))
    (hleft : ∀ r : Fin q, B r ≤ C (2 * (r.val : ZMod (q * 2)) - anchor))
    (hright : ∀ r : Fin q, B r ≤ C (2 * (r.val : ZMod (q * 2)) - anchor - 1)) :
    ∀ r : Fin q, B r = C (2 * (r.val : ZMod (q * 2)) - anchor) ∧
      B r = C (2 * (r.val : ZMod (q * 2)) - anchor - 1) := by
  have hbudget : 2 * (∑ r : Fin q, B r) = ∑ t : ZMod (q * 2), C t := by
    rw [Finset.mul_sum]
    simp_rw [hcompat]
    exact refinement_residue_sum q C
  let f := fun x : Fin q × Fin 2 => B x.1
  let g := fun x : Fin q × Fin 2 => C (reflectedResidueEquiv q anchor x)
  have hle : ∀ x, f x ≤ g x := by
    intro ⟨r, j⟩
    rcases (show j = 0 ∨ j = 1 from by omega) with rfl | rfl
    · simpa only [f, g, reflectedResidueEquiv_zero] using hleft r
    · simpa only [f, g, reflectedResidueEquiv_one] using hright r
  have heqsum : (∑ x, f x) = ∑ x, g x := by
    calc
      _ = 2 * ∑ r : Fin q, B r := by
        simp only [f, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib, two_mul]
      _ = ∑ t : ZMod (q * 2), C t := hbudget
      _ = ∑ x, g x := (reflectedResidueEquiv q anchor).sum_comp C |>.symm
  have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun x _ => hle x)).mp heqsum
  intro r
  exact ⟨by simpa only [f, g, reflectedResidueEquiv_zero] using heq (r, 0) (Finset.mem_univ _),
    by simpa only [f, g, reflectedResidueEquiv_one] using heq (r, 1) (Finset.mem_univ _)⟩

private theorem refinement_fiber_sum (q : ℕ) [NeZero q]
    (B : Fin q → ℝ) (C : ZMod (q * 2) → ℝ)
    (hcompat : ∀ r : Fin q, 2 * B r = C (r.val : ZMod (q * 2)) + C ((r.val : ZMod (q * 2)) + q))
    (t : ZMod q) :
    (∑ u : ZMod (q * 2), if residueProjection q u = t then C u else 0) =
      2 * B ((ZMod.finEquiv q).symm t) := by
  classical
  rw [← (refinementResidueEquiv q).sum_comp (fun u => if residueProjection q u = t then C u else 0),
    Fintype.sum_prod_type]
  have hinner : ∀ r : Fin q,
      (∑ j : Fin 2, if residueProjection q (refinementResidueEquiv q (r, j)) = t then
        C (refinementResidueEquiv q (r, j)) else 0) =
        if ZMod.finEquiv q r = t then 2 * B r else 0 := by
    intro r
    simp only [refinementResidueEquiv_projection]
    by_cases he : ZMod.finEquiv q r = t
    · simp only [he, ite_true, Fin.sum_univ_two, refinementResidueEquiv_apply,
        Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero]
      exact (hcompat r).symm
    · simp only [he, ite_false, Finset.sum_const_zero]
  simp_rw [hinner]
  have hsum : (∑ r : Fin q, if ZMod.finEquiv q r = t then 2 * B r else 0) =
      ∑ r : ZMod q, if r = t then 2 * B ((ZMod.finEquiv q).symm r) else 0 := by
    apply Fintype.sum_equiv (ZMod.finEquiv q).toEquiv
    intro r
    simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, RingEquiv.symm_apply_apply]
  rw [hsum]
  simp

theorem binaryStationary_of_reflected_inequalities (q : ℕ) [NeZero q]
    (anchor : ZMod (q * 2)) (B : Fin q → ℝ) (C : ZMod (q * 2) → ℝ)
    (hcompat : ∀ r : Fin q, 2 * B r = C (r.val : ZMod (q * 2)) + C ((r.val : ZMod (q * 2)) + q))
    (hleft : ∀ r : Fin q, B r ≤ C (2 * (r.val : ZMod (q * 2)) - anchor))
    (hright : ∀ r : Fin q, B r ≤ C (2 * (r.val : ZMod (q * 2)) - anchor - 1)) :
    BinaryStationary q (residueProjection q anchor) (fun t => B ((ZMod.finEquiv q).symm t)) := by
  classical
  have heq := reflected_residue_equalities q anchor B C hcompat hleft hright
  intro t
  have hsum : (∑ u : ZMod (q * 2), if residueProjection q u = t then C u else 0) =
      ∑ r : Fin q, ((if 2 * ZMod.finEquiv q r - residueProjection q anchor = t then B r else 0) +
        (if 2 * ZMod.finEquiv q r - residueProjection q anchor - 1 = t then B r else 0)) := by
    rw [← (reflectedResidueEquiv q anchor).sum_comp
      (fun u => if residueProjection q u = t then C u else 0), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro r _
    rw [Fin.sum_univ_two, reflectedResidueEquiv_projection_zero, reflectedResidueEquiv_projection_one,
      reflectedResidueEquiv_zero, reflectedResidueEquiv_one, ← (heq r).1, ← (heq r).2]
  have hsum' : (∑ r : Fin q,
      ((if 2 * ZMod.finEquiv q r - residueProjection q anchor = t then B r else 0) +
        (if 2 * ZMod.finEquiv q r - residueProjection q anchor - 1 = t then B r else 0))) =
      ∑ r : ZMod q, ((if 2 * r - residueProjection q anchor = t then B ((ZMod.finEquiv q).symm r) else 0) +
        (if 2 * r - residueProjection q anchor - 1 = t then B ((ZMod.finEquiv q).symm r) else 0)) := by
    apply Fintype.sum_equiv (ZMod.finEquiv q).toEquiv
    intro r
    simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, RingEquiv.symm_apply_apply]
  have hfiber := refinement_fiber_sum q B C hcompat t
  rw [hsum, hsum'] at hfiber
  rw [← Finset.sum_div]
  linarith only [hfiber]

theorem ConstantResidueProfileLimits.half_of_reflections {ratio : ℝ} {w : NearFullWindows ratio}
    {b : ∀ q : ℕ, Fin q → ℝ} {φ : ℕ → ℕ} (h : ConstantResidueProfileLimits w b φ)
    (hφ : StrictMono φ) (hratio : 1 < ratio) (hhalf : b 1 0 = 1 / 2)
    (q : ℕ) [NeZero q] (anchor : ZMod (q * 2))
    (hleft : ∀ r : Fin q, b q r ≤ residueDensity b (q * 2) (2 * (r.val : ZMod (q * 2)) - anchor))
    (hright : ∀ r : Fin q, b q r ≤ residueDensity b (q * 2) (2 * (r.val : ZMod (q * 2)) - anchor - 1)) :
    ∀ r : Fin q, b q r = 1 / 2 := by
  have hcompat : ∀ r : Fin q, 2 * b q r = residueDensity b (q * 2) (r.val : ZMod (q * 2)) +
      residueDensity b (q * 2) ((r.val : ZMod (q * 2)) + q) := by
    intro r
    have hh := h.doubling hφ hratio q r
    have he₀ := residueDensity_natCastFin b (q * 2) (refinedResidue r (0 : Fin 2))
    have he₁ := residueDensity_natCastFin b (q * 2) (refinedResidue r (1 : Fin 2))
    simp only [refinedResidue, Fin.val_zero, Fin.val_one, mul_zero, mul_one, add_zero,
      Nat.cast_add] at he₀ he₁
    simp only [refinedResidue, Fin.val_zero, Fin.val_one, mul_zero, mul_one, add_zero] at hh
    rwa [← he₀, ← he₁] at hh
  have hstationary := binaryStationary_of_reflected_inequalities q anchor (b q)
    (residueDensity b (q * 2)) hcompat hleft hright
  have hflat := binaryStationary_constant hstationary
  have hpair : ∀ r s : Fin q, b q r = b q s := by
    intro r s
    have hh := (hflat (ZMod.finEquiv q r)).trans (hflat (ZMod.finEquiv q s)).symm
    simpa only [RingEquiv.symm_apply_apply] using hh
  intro r
  have hsum : (q : ℝ) * b q r = (q : ℝ) / 2 := by
    calc
      _ = ∑ _s : Fin q, b q r := by simp
      _ = ∑ s : Fin q, b q s := Finset.sum_congr rfl (fun s _ => hpair r s)
      _ = _ := h.sum_eq_half hφ hratio hhalf q
  apply mul_left_cancel₀ (show (q : ℝ) ≠ 0 from by exact_mod_cast NeZero.ne q)
  linarith only [hsum]

end Erdos197Density

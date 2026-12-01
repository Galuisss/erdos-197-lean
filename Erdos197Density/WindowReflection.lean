import Erdos197Density.WindowProfile

/-! Reflection inequalities for the half-prefix marks. -/

namespace Erdos197Density

theorem AnchoredWindow.anchor_lt_scale {ratio : ℝ} {i : ℕ} (w : AnchoredWindow ratio i) :
    w.anchor < w.scale := by
  by_contra hn
  have := (w.anchors_before w.anchor (by omega) w.anchor_mem).1
  omega

theorem AnchoredWindow.anchor_succ_lt_scale {ratio : ℝ} {i : ℕ} (w : AnchoredWindow ratio i) :
    w.anchor + 1 < w.scale := by
  by_contra hn
  have := (w.anchors_before (w.anchor + 1) (by omega) w.anchor_succ_mem).2
  omega

theorem AnchoredWindow.mark_eq_one_iff {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) (n : ℕ) :
    w.mark n = 1 ↔ n ∈ w.entries ∧ w.rank n < w.halfCut := by
  classical
  simp only [mark, ite_eq_left_iff, zero_ne_one, imp_false, not_not]

/-- Reflection about a visited point preserves its prefix mark when the reflected
point is present in the window and the anchor precedes the window. -/
theorem AnchoredWindow.old_anchor_mark_le {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) {a y z : ℕ} (ha : a ∈ w.points) (haN : a < w.scale)
    (habefore : ∀ x, w.scale ≤ x → x ∈ w.points → w.rank a < w.rank x)
    (hy : y ∈ w.entries) (hz : z ∈ w.entries) (heq : a + z = 2 * y) :
    w.mark y ≤ w.mark z := by
  classical
  have hyN : w.scale ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
  have hyS := w.entries_subset hy
  have hzS := w.entries_subset hz
  by_cases hym : w.rank y < w.halfCut
  · have hzy : w.rank z < w.rank y :=
      w.admissible.reflection_before ha hyS hzS (by omega) heq (habefore y hyN hyS)
    have hzm : w.rank z < w.halfCut := hzy.trans hym
    simp only [mark, hy, hz, hym, hzm, and_self, ite_true, le_refl]
  · simp only [mark, hym, and_false, ite_false]
    exact (w.mark_unit z).1

theorem AnchoredWindow.reflection_mark_le {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) {y z : ℕ}
    (hy : y ∈ w.entries) (hz : z ∈ w.entries) (heq : w.anchor + z = 2 * y) :
    w.mark y ≤ w.mark z :=
  w.old_anchor_mark_le w.anchor_mem w.anchor_lt_scale
    (fun x hx hxS => (w.anchors_before x hx hxS).1) hy hz heq

theorem AnchoredWindow.reflection_succ_mark_le {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) {y z : ℕ}
    (hy : y ∈ w.entries) (hz : z ∈ w.entries) (heq : w.anchor + 1 + z = 2 * y) :
    w.mark y ≤ w.mark z :=
  w.old_anchor_mark_le w.anchor_succ_mem w.anchor_succ_lt_scale
    (fun x hx hxS => (w.anchors_before x hx hxS).2) hy hz heq

end Erdos197Density

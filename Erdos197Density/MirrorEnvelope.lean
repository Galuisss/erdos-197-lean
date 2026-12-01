import Erdos197Density.Basic

/-! The rational mirror envelope for the lower-density cut. -/

namespace Erdos197Density.MirrorEnvelope

noncomputable section

def hStar : ℝ := 2 / 41
def κ : ℝ := 21085 / 18204

def mirrorDefect (m : ℕ) (x : ℝ) : ℝ := (min (1 - x) (x + (m : ℝ) / 2)) ^ 2

private def lower (n : ℕ) : ℝ := hStar + (1 - hStar) * (n : ℝ) / 2
private def bend (m : ℕ) : ℝ := (2 - (m : ℝ)) / 4
private def endpoint (m n : ℕ) (i : Fin 3) : ℝ :=
  if i = 0 then lower n else if i = 1 then max (lower n) (bend m) else 1

private theorem defect_left (m : ℕ) {x : ℝ} (hx : x ≤ bend m) :
    mirrorDefect m x = (x + (m : ℝ) / 2) ^ 2 := by
  unfold mirrorDefect
  rw [min_eq_right]
  dsimp [bend] at hx
  linarith

private theorem defect_right (m : ℕ) {x : ℝ} (hx : bend m ≤ x) :
    mirrorDefect m x = (1 - x) ^ 2 := by
  unfold mirrorDefect
  rw [min_eq_left]
  dsimp [bend] at hx
  linarith

private theorem quadratic_endpoint_bound {a b x c k M : ℝ}
    (ha : a ≤ x) (hb : x ≤ b)
    (hleft : (a + c) ^ 2 - k * a ≤ M) (hright : (b + c) ^ 2 - k * b ≤ M) :
    (x + c) ^ 2 - k * x ≤ M := by
  by_cases hab : a = b
  · have hxa : x = a := by linarith
    simpa only [hxa] using hleft
  have hablt : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) hab)
  have hL := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) (sub_nonpos.mpr hleft)
  have hR := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) (sub_nonpos.mpr hright)
  have hP := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)) hablt.le
  have hh : (b - a) * ((x + c) ^ 2 - k * x - M) ≤ 0 := by
    nlinarith only [hL, hR, hP]
  by_contra hgoal
  have hpos := mul_pos hablt (sub_pos.mpr (lt_of_not_ge hgoal))
  linarith only [hh, hpos]

private theorem one_variable_bound (m n : ℕ) (hn : n ≤ 2) {x C : ℝ}
    (hx : lower n ≤ x) (hxone : x ≤ 1)
    (hends : ∀ i : Fin 3, mirrorDefect m (endpoint m n i) - κ * endpoint m n i ≤ C) :
    mirrorDefect m x - κ * x ≤ C := by
  have hlow : lower n ≤ 1 := by
    have hnReal : (n : ℝ) ≤ 2 := by exact_mod_cast hn
    dsimp [lower, hStar]
    linarith
  have hbend : bend m ≤ 1 := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    dsimp [bend]
    linarith
  have he0 := hends 0
  have he1 := hends 1
  have he2 := hends 2
  simp only [endpoint, ite_true, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false] at he0 he1 he2
  by_cases hlb : lower n ≤ bend m
  · rw [max_eq_right hlb] at he1
    by_cases hxb : x ≤ bend m
    · rw [defect_left m hxb]
      rw [defect_left m hlb] at he0
      rw [defect_left m le_rfl] at he1
      exact quadratic_endpoint_bound hx hxb he0 he1
    · have hbx : bend m ≤ x := le_of_not_ge hxb
      rw [defect_right m hbx]
      rw [defect_right m le_rfl] at he1
      rw [defect_right m hbend] at he2
      have hh := quadratic_endpoint_bound (c := -1) (k := κ) (M := C) hbx hxone
        (by nlinarith only [he1]) (by nlinarith only [he2])
      nlinarith only [hh]
  · have hbl : bend m ≤ lower n := le_of_not_ge hlb
    rw [defect_right m (hbl.trans hx)]
    rw [defect_right m hbl] at he0
    rw [defect_right m hbend] at he2
    have hh := quadratic_endpoint_bound (c := -1) (k := κ) (M := C) hx hxone
      (by nlinarith only [he0]) (by nlinarith only [he2])
    nlinarith only [hh]

/-- Exact rational checks of endpoints and bends for the six unordered mirror types. -/
private theorem endpoint_certificate (m n i j : Fin 3) :
    mirrorDefect m (endpoint m n i) + mirrorDefect n (endpoint n m j) ≤
      2 * hStar ^ 2 + κ * (endpoint m n i + endpoint n m j - 2 * hStar) := by
  fin_cases m <;> fin_cases n <;> fin_cases i <;> fin_cases j <;>
    norm_num [mirrorDefect, endpoint, lower, bend, hStar, κ]

theorem mirror_envelope (m n : ℕ) (hm : m ≤ 2) (hn : n ≤ 2) {x y : ℝ}
    (hx : hStar + (1 - hStar) * (n : ℝ) / 2 ≤ x) (hxone : x ≤ 1)
    (hy : hStar + (1 - hStar) * (m : ℝ) / 2 ≤ y) (hyone : y ≤ 1) :
    mirrorDefect m x + mirrorDefect n y ≤ 2 * hStar ^ 2 + κ * (x + y - 2 * hStar) := by
  let M := 2 * hStar ^ 2 - 2 * κ * hStar
  have hybound : ∀ i : Fin 3, mirrorDefect n y - κ * y ≤
      M - (mirrorDefect m (endpoint m n i) - κ * endpoint m n i) := by
    intro i
    apply one_variable_bound n m hm hy hyone
    intro j
    have hh := endpoint_certificate (⟨m, by omega⟩ : Fin 3) (⟨n, by omega⟩ : Fin 3) i j
    dsimp only at hh
    dsimp [M]
    linarith
  have hxbound : mirrorDefect m x - κ * x ≤ M - (mirrorDefect n y - κ * y) := by
    apply one_variable_bound m n hn hx hxone
    intro i
    linarith only [hybound i]
  dsimp [M] at hxbound
  linarith only [hxbound]

theorem mirrorDefect_lipschitz (m : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |mirrorDefect m x - mirrorDefect m y| ≤ 2 * |x - y| := by
  let u := min (1 - x) (x + (m : ℝ) / 2)
  let v := min (1 - y) (y + (m : ℝ) / 2)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hu : 0 ≤ u ∧ u ≤ 1 := ⟨le_min (by linarith [hx.2]) (by linarith [hx.1]),
    (min_le_left _ _).trans (by linarith [hx.1])⟩
  have hv : 0 ≤ v ∧ v ≤ 1 := ⟨le_min (by linarith [hy.2]) (by linarith [hy.1]),
    (min_le_left _ _).trans (by linarith [hy.1])⟩
  have hfirst : |(1 - x) - (1 - y)| = |x - y| := by
    rw [show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg]
  have hsecond : |(x + (m : ℝ) / 2) - (y + (m : ℝ) / 2)| = |x - y| := by
    congr 1
    ring
  have hmin : |u - v| ≤ |x - y| := by
    simpa only [hfirst, hsecond, max_self] using
      abs_min_sub_min_le_max (1 - x) (x + (m : ℝ) / 2) (1 - y) (y + (m : ℝ) / 2)
  have hsum : |u + v| ≤ 2 := by rw [abs_of_nonneg (add_nonneg hu.1 hv.1)]; linarith
  calc
    |mirrorDefect m x - mirrorDefect m y| = |u - v| * |u + v| := by
      change |u ^ 2 - v ^ 2| = _
      rw [show u ^ 2 - v ^ 2 = (u - v) * (u + v) by ring, abs_mul]
    _ ≤ |x - y| * |u + v| := mul_le_mul_of_nonneg_right hmin (abs_nonneg _)
    _ ≤ |x - y| * 2 := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = 2 * |x - y| := mul_comm _ _

theorem mirrorDefect_lipschitzOn (m : ℕ) :
    LipschitzOnWith 2 (mirrorDefect m) (Set.Icc (0 : ℝ) 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa only [Real.dist_eq, NNReal.coe_ofNat] using mirrorDefect_lipschitz m hx hy

theorem mirror_envelope_with_error (m n : ℕ) (hm : m ≤ 2) (hn : n ≤ 2) {x y δ : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (hxl : hStar + (1 - hStar) * (n : ℝ) / 2 - δ ≤ x)
    (hyl : hStar + (1 - hStar) * (m : ℝ) / 2 - δ ≤ y) :
    mirrorDefect m x + mirrorDefect n y ≤
      2 * hStar ^ 2 + κ * (x + y - 2 * hStar) + (4 + 2 * κ) * δ := by
  let x' := max x (lower n)
  let y' := max y (lower m)
  have hnReal : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  have hmReal : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  have hln : lower n ≤ 1 := by dsimp [lower, hStar]; linarith
  have hlm : lower m ≤ 1 := by dsimp [lower, hStar]; linarith
  have hx' : x' ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hln⟩
  have hy' : y' ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hy.1.trans (le_max_left _ _), max_le hy.2 hlm⟩
  have hxdiff : 0 ≤ x' - x ∧ x' - x ≤ δ := by
    refine ⟨sub_nonneg.mpr (le_max_left _ _), ?_⟩
    apply sub_le_iff_le_add.mpr
    exact max_le (by linarith) (by dsimp [lower] at *; linarith)
  have hydiff : 0 ≤ y' - y ∧ y' - y ≤ δ := by
    refine ⟨sub_nonneg.mpr (le_max_left _ _), ?_⟩
    apply sub_le_iff_le_add.mpr
    exact max_le (by linarith) (by dsimp [lower] at *; linarith)
  have henv := mirror_envelope m n hm hn (le_max_right x (lower n)) hx'.2
    (le_max_right y (lower m)) hy'.2
  have hxLip := mirrorDefect_lipschitz m hx hx'
  have hyLip := mirrorDefect_lipschitz n hy hy'
  rw [abs_sub_comm x x', abs_of_nonneg hxdiff.1] at hxLip
  rw [abs_sub_comm y y', abs_of_nonneg hydiff.1] at hyLip
  have hxVal := (le_abs_self (mirrorDefect m x - mirrorDefect m x')).trans hxLip
  have hyVal := (le_abs_self (mirrorDefect n y - mirrorDefect n y')).trans hyLip
  have hk : 0 ≤ κ := by norm_num [κ]
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hxdiff.2 hydiff.2) hk
  nlinarith only [henv, hxVal, hyVal, hxdiff.2, hydiff.2, hsum]

theorem cut_defect_le (m : ℕ) {a h : ℝ} (ha : 0 ≤ a) (hhalf : a ≤ 1 / 2)
    (hfull : a + h ≤ 1) (hreflect : 1 / 2 - (m : ℝ) / 4 ≤ a + h)
    (_hh : h ∈ Set.Icc (0 : ℝ) 1) :
    |2 * (a + h / 2) - 1| ^ 2 ≤ mirrorDefect m h := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hfirst : |2 * (a + h / 2) - 1| ≤ 1 - h := by
    apply abs_le.mpr
    constructor <;> linarith
  have hsecond : |2 * (a + h / 2) - 1| ≤ h + (m : ℝ) / 2 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hmin := le_min hfirst hsecond
  have hsum : 0 ≤ min (1 - h) (h + (m : ℝ) / 2) + |2 * (a + h / 2) - 1| :=
    add_nonneg ((abs_nonneg _).trans hmin) (abs_nonneg _)
  have hhprod := mul_nonneg (sub_nonneg.mpr hmin) hsum
  unfold mirrorDefect
  nlinarith only [hhprod]

theorem cut_defect_le_with_error (m : ℕ) {a h δ : ℝ} (ha : 0 ≤ a)
    (hhalf : a ≤ 1 / 2 + δ) (hfull : a + h ≤ 1)
    (hreflect : 1 / 2 - (m : ℝ) / 4 - δ ≤ a + h)
    (hh : h ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) :
    |2 * (a + h / 2) - 1| ^ 2 ≤ mirrorDefect m h + 4 * δ := by
  let z := |2 * (a + h / 2) - 1|
  let d := min (1 - h) (h + (m : ℝ) / 2)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hz : 0 ≤ z := abs_nonneg _
  have hfirst : z ≤ 1 - h := by apply abs_le.mpr; constructor <;> linarith
  have hsecond : z ≤ h + (m : ℝ) / 2 + 2 * δ := by
    apply abs_le.mpr
    constructor <;> linarith
  have hd : 0 ≤ d ∧ d ≤ 1 :=
    ⟨le_min (by linarith [hh.2]) (by linarith [hh.1]),
      (min_le_left _ _).trans (by linarith [hh.1])⟩
  have hzd : z - d ≤ 2 * δ := by
    by_cases hcompare : 1 - h ≤ h + (m : ℝ) / 2
    · dsimp [d]
      rw [min_eq_left hcompare]
      linarith
    · dsimp [d]
      rw [min_eq_right (le_of_not_ge hcompare)]
      linarith
  have hzOne : z ≤ 1 := by linarith [hh.1]
  have hsum : 0 ≤ z + d := add_nonneg hz hd.1
  have hmul := mul_le_mul_of_nonneg_right hzd hsum
  have hδsum := mul_le_mul_of_nonneg_left (show z + d ≤ 2 by linarith) (show 0 ≤ 2 * δ by positivity)
  change z ^ 2 ≤ d ^ 2 + 4 * δ
  nlinarith only [hmul, hδsum]

theorem sum_mirror_envelope_with_error {ι : Type*} [Fintype ι]
    (τ : ι ≃ ι) (hτ : ∀ j, τ (τ j) = j) (e : ι → ℕ) (he : ∀ j, e j ≤ 2)
    (holes : ι → ℝ) (hholes : ∀ j, holes j ∈ Set.Icc (0 : ℝ) 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hlower : ∀ j, hStar + (1 - hStar) * (e (τ j) : ℝ) / 2 - δ ≤ holes j) :
    (∑ j, mirrorDefect (e j) (holes j)) ≤
      (Fintype.card ι : ℝ) * hStar ^ 2 +
        κ * ((∑ j, holes j) - Fintype.card ι * hStar) +
          (2 + κ) * δ * Fintype.card ι := by
  have hpair : ∀ j, mirrorDefect (e j) (holes j) + mirrorDefect (e (τ j)) (holes (τ j)) ≤
      2 * hStar ^ 2 + κ * (holes j + holes (τ j) - 2 * hStar) + (4 + 2 * κ) * δ := by
    intro j
    apply mirror_envelope_with_error (e j) (e (τ j)) (he j) (he (τ j))
      (hholes j) (hholes (τ j)) hδ (hlower j)
    simpa only [hτ j] using hlower (τ j)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpair j)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [Equiv.sum_comp τ (fun j => mirrorDefect (e j) (holes j)), Equiv.sum_comp τ holes] at hsum
  nlinarith only [hsum]

theorem sum_mirror_envelope {ι : Type*} [Fintype ι]
    (τ : ι ≃ ι) (hτ : ∀ j, τ (τ j) = j) (e : ι → ℕ) (he : ∀ j, e j ≤ 2)
    (holes : ι → ℝ) (hholes : ∀ j, holes j ∈ Set.Icc (0 : ℝ) 1)
    (hlower : ∀ j, hStar + (1 - hStar) * (e (τ j) : ℝ) / 2 ≤ holes j) :
    (∑ j, mirrorDefect (e j) (holes j)) ≤
      (Fintype.card ι : ℝ) * hStar ^ 2 + κ * ((∑ j, holes j) - Fintype.card ι * hStar) := by
  simpa only [sub_zero, mul_zero, zero_mul, add_zero] using
    sum_mirror_envelope_with_error τ hτ e he holes hholes 0 le_rfl (by simpa using hlower)

theorem beta_pair_lower_value :
    (1 - hStar ^ 2 - κ * ((1 / 18 : ℝ) - hStar)) / 2 = 13297159 / 26869104 := by
  norm_num [hStar, κ]

theorem beta_pair_lower_margin :
    (493890 / 1000000 : ℝ) + 99 / 100000 <
      (1 - hStar ^ 2 - κ * ((1 / 18 : ℝ) - hStar)) / 2 := by
  norm_num [hStar, κ]

end
end Erdos197Density.MirrorEnvelope

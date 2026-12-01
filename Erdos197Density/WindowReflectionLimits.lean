import Erdos197Density.WindowCounts
import Erdos197Density.WindowStationarity

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

noncomputable section
open Classical

/-- Injecting visited sources through an old anchor loses only missing reflected points. -/
theorem AnchoredWindow.reflection_card_le {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) {a : ℕ} (ha : a ∈ w.points) (haN : a < w.scale)
    (habefore : ∀ x, w.scale ≤ x → x ∈ w.points → w.rank a < w.rank x)
    (Y Z : Finset ℕ)
    (hY : ∀ y ∈ Y, y ∈ w.entries ∧ w.rank y < w.halfCut)
    (himage : ∀ y ∈ Y, 2 * y - a ∈ Z)
    (hwindow : ∀ y ∈ Y, w.scale ≤ 2 * y - a ∧ 2 * y - a ≤ ⌊ratio * w.scale⌋₊) :
    Y.card ≤ (Z.filter (fun z => w.mark z = 1)).card +
      missingCount w.points w.scale ⌊ratio * w.scale⌋₊ := by
  let H := (Finset.Icc w.scale ⌊ratio * w.scale⌋₊).filter (· ∈ positiveComplement w.points)
  have hN : 1 ≤ w.scale := by have := w.scale_lower; omega
  have hH : H.card = missingCount w.points w.scale ⌊ratio * w.scale⌋₊ := by
    simp only [H, missingCount, intervalCount, max_eq_right hN]
  have hinj : Set.InjOn (fun y : ℕ => 2 * y - a) Y := by
    intro y hy z hz he
    change 2 * y - a = 2 * z - a at he
    have hyN := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hY y hy).1).1).1
    have hzN := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hY z hz).1).1).1
    omega
  have hsub : Y.image (fun y => 2 * y - a) ⊆ Z.filter (fun z => w.mark z = 1) ∪ H := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hyloc, hycut⟩ := hY y hy
    obtain ⟨hzlo, hzhi⟩ := hwindow y hy
    by_cases hzS : 2 * y - a ∈ w.points
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨himage y hy, ?_⟩
      have hzentries : 2 * y - a ∈ w.entries :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hzlo, hzhi⟩, hzS⟩
      have hymark : w.mark y = 1 := (w.mark_eq_one_iff y).mpr ⟨hyloc, hycut⟩
      have hyN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hyloc).1).1
      have hle := w.old_anchor_mark_le ha haN habefore hyloc hzentries (by omega)
      rw [hymark] at hle
      exact le_antisymm (w.mark_unit _).2 hle
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hzlo, hzhi⟩,
        ⟨by change 1 ≤ 2 * y - a; omega, hzS⟩⟩
  calc
    Y.card = (Y.image (fun y => 2 * y - a)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Z.filter (fun z => w.mark z = 1) ∪ H).card := Finset.card_le_card hsub
    _ ≤ (Z.filter (fun z => w.mark z = 1)).card + H.card := Finset.card_union_le _ _
    _ = _ := by rw [hH]

private theorem reflected_residue_cast (q : ℕ) [NeZero q] {r y a : ℕ}
    (hyr : y % q = r) (ha : a ≤ 2 * y) :
    ((2 * y - a : ℕ) : ZMod (q * 2)) = 2 * (r : ZMod (q * 2)) - (a : ZMod (q * 2)) := by
  have hdecomp := Nat.mod_add_div y q
  rw [hyr] at hdecomp
  have he : 2 * y = (q * 2) * (y / q) + 2 * r := by nlinarith only [hdecomp]
  rw [Nat.cast_sub ha]
  congr 1
  rw [he, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  simp only [Nat.cast_mul, Nat.cast_ofNat]


/-- The finite reflection comparison on one residue grid, with exactly the full-window hole budget. -/
theorem AnchoredWindow.reflection_grid_sum_le {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) {a : ℕ} (ha : a ∈ w.points) (haN : a < w.scale)
    (habefore : ∀ x, w.scale ≤ x → x ∈ w.points → w.rank a < w.rank x)
    {q r A B s : ℕ} (hq : 0 < q) (hr : r < q) (hAB : A ≤ B) (hs : s < q * 2)
    (hres : (2 * (r : ZMod (q * 2)) - (a : ZMod (q * 2))) = (s : ZMod (q * 2)))
    (hstart : w.scale ≤ q * A + r)
    (hstop : 2 * (q * B + r) - a ≤ ⌊ratio * w.scale⌋₊ + 1) :
    (∑ k ∈ Finset.Ico A B, w.mark (q * k + r)) ≤
      (∑ k ∈ Finset.Ico ((2 * (q * A + r) - a) / (q * 2))
        ((2 * (q * B + r) - a) / (q * 2)), w.mark ((q * 2) * k + s)) +
          (missingCount w.points w.scale ⌊ratio * w.scale⌋₊ : ℝ) := by
  let : NeZero q := ⟨by omega⟩
  let p := q * 2
  let L := 2 * (q * A + r) - a
  let U := 2 * (q * B + r) - a
  have hsourceMod : ∀ k, (q * k + r) % q = r := by intro k; simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
  have hlowAnchor : a ≤ 2 * (q * A + r) := by omega
  have hhighAnchor : a ≤ 2 * (q * B + r) := by
    have hmul := Nat.mul_le_mul_left q hAB
    omega
  have hreflectionMod : ∀ y, y % q = r → a ≤ 2 * y → (2 * y - a) % p = s := by
    intro y hyr hay
    have hc := (reflected_residue_cast q hyr hay).trans hres
    have hv := congrArg ZMod.val hc
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hs] using hv
  have hLmod : L % p = s := hreflectionMod _ (hsourceMod A) hlowAnchor
  have hUmod : U % p = s := hreflectionMod _ (hsourceMod B) hhighAnchor
  have hLeq : p * (L / p) + s = L := by
    have he := Nat.mod_add_div L p
    rw [hLmod] at he
    omega
  have hUeq : p * (U / p) + s = U := by
    have he := Nat.mod_add_div U p
    rw [hUmod] at he
    omega
  let Y := (Finset.Ico (q * A + r) (q * B + r)).filter
    (fun y => y % q = r ∧ y ∈ w.entries ∧ w.rank y < w.halfCut)
  let Z := (Finset.Ico (p * (L / p) + s) (p * (U / p) + s)).filter (fun z => z % p = s)
  have hY : ∀ y ∈ Y, y ∈ w.entries ∧ w.rank y < w.halfCut := by
    intro y hy
    exact (Finset.mem_filter.mp hy).2.2
  have himage : ∀ y ∈ Y, 2 * y - a ∈ Z := by
    intro y hy
    obtain ⟨hyint, hyr, _, _⟩ := Finset.mem_filter.mp hy
    obtain ⟨hylo, hyhi⟩ := Finset.mem_Ico.mp hyint
    have hay : a ≤ 2 * y := by omega
    apply Finset.mem_filter.mpr
    rw [hLeq, hUeq]
    exact ⟨Finset.mem_Ico.mpr ⟨by dsimp [L]; omega, by dsimp [U]; omega⟩,
      hreflectionMod y hyr hay⟩
  have hwindow : ∀ y ∈ Y, w.scale ≤ 2 * y - a ∧ 2 * y - a ≤ ⌊ratio * w.scale⌋₊ := by
    intro y hy
    have hyint := (Finset.mem_filter.mp hy).1
    obtain ⟨hylo, hyhi⟩ := Finset.mem_Ico.mp hyint
    omega
  have hfinite := w.reflection_card_le ha haN habefore Y Z hY himage hwindow
  have htarget : Z.filter (fun z => w.mark z = 1) =
      (Finset.Ico (p * (L / p) + s) (p * (U / p) + s)).filter
        (fun z => z % p = s ∧ z ∈ w.entries ∧ w.rank z < w.halfCut) := by
    ext z
    simp only [Z, Finset.mem_filter, w.mark_eq_one_iff]
    tauto
  rw [htarget] at hfinite
  have hreal : (Y.card : ℝ) ≤
      (((Finset.Ico (p * (L / p) + s) (p * (U / p) + s)).filter
        (fun z => z % p = s ∧ z ∈ w.entries ∧ w.rank z < w.halfCut)).card : ℝ) +
          missingCount w.points w.scale ⌊ratio * w.scale⌋₊ := by exact_mod_cast hfinite
  change _ ≤ _ + _
  rw [w.residue_grid_sum_eq_card hq hr,
    w.residue_grid_sum_eq_card (show 0 < p by dsimp [p]; omega) hs]
  exact hreal


private theorem scaled_nat_div_tendsto {N L : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (p : ℕ) (hp : 0 < p) {x : ℝ}
    (hL : Tendsto (fun n => (L n : ℝ) / N n) atTop (nhds x)) :
    Tendsto (fun n => (p : ℝ) * ((L n / p : ℕ) : ℝ) / N n) atTop (nhds x) := by
  have hNreal : Tendsto (fun n => (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hmod : Tendsto (fun n => ((L n % p : ℕ) : ℝ) / N n) atTop (nhds 0) := by
    apply squeeze_zero (fun _ => by positivity) _ (hNreal.const_div_atTop (p : ℝ))
    intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (Nat.mod_lt (L n) hp).le
  have he : ∀ n, (p : ℝ) * ((L n / p : ℕ) : ℝ) / N n = (L n : ℝ) / N n - ((L n % p : ℕ) : ℝ) / N n := by
    intro n
    have hnat := Nat.div_add_mod (L n) p
    have hreal : (p : ℝ) * ((L n / p : ℕ) : ℝ) + ((L n % p : ℕ) : ℝ) = L n := by exact_mod_cast hnat
    have hd := congrArg (fun z : ℝ => z / N n) hreal
    rw [add_div] at hd
    linarith only [hd]
  have h := hL.sub hmod
  simpa only [← he, sub_zero] using h

private theorem NearFullWindows.grid_endpoint_tendsto {ratio : ℝ} (w : NearFullWindows ratio)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {q : ℕ} (hq : 0 < q) (r : ℕ)
    {A : ℝ} (hA : 0 ≤ A) :
    Tendsto (fun n => ((q * ⌊((w (φ n)).scale : ℝ) * A / q⌋₊ + r : ℕ) : ℝ) /
      (w (φ n)).scale) atTop (nhds A) := by
  have hscale : Tendsto (fun n => ((w (φ n)).scale : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (w.scale_tendsto.comp hφ.tendsto_atTop)
  have h := (w.scaled_floor_tendsto hφ hq hA).add (hscale.const_div_atTop (r : ℝ))
  convert h using 1
  · funext n
    push_cast
    ring
  · simp only [add_zero]

private theorem NearFullWindows.grid_endpoint_ge_scale_eventually {ratio : ℝ}
    (w : NearFullWindows ratio) {φ : ℕ → ℕ} (hφ : StrictMono φ) {q : ℕ} (hq : 0 < q)
    (r : ℕ) {A : ℝ} (hA : 1 < A) :
    ∀ᶠ n in atTop, (w (φ n)).scale ≤ q * ⌊((w (φ n)).scale : ℝ) * A / q⌋₊ + r := by
  have ht := w.grid_endpoint_tendsto hφ hq r (by linarith : 0 ≤ A)
  filter_upwards [(tendsto_order.mp ht).1 1 hA] with n hn
  have hN : (0 : ℝ) < (w (φ n)).scale := by exact_mod_cast (show 0 < (w (φ n)).scale by have := (w (φ n)).scale_lower; omega)
  have hm := (lt_div_iff₀ hN).mp hn
  have hh : ((w (φ n)).scale : ℝ) < (q * ⌊((w (φ n)).scale : ℝ) * A / q⌋₊ + r : ℕ) := by simpa only [one_mul] using hm
  exact_mod_cast hh.le

private theorem NearFullWindows.reflected_grid_endpoint_tendsto {ratio : ℝ}
    (w : NearFullWindows ratio) {φ : ℕ → ℕ} (hφ : StrictMono φ) {q : ℕ} (hq : 0 < q)
    (r : ℕ) (a : ℕ → ℕ) (haN : ∀ n, a n < (w (φ n)).scale)
    (haRatio : Tendsto (fun n => (a n : ℝ) / (w (φ n)).scale) atTop (nhds 0))
    {A : ℝ} (hA : 1 < A) :
    Tendsto (fun n => ((q * 2 : ℕ) : ℝ) *
      (((2 * (q * ⌊((w (φ n)).scale : ℝ) * A / q⌋₊ + r) - a n) / (q * 2) : ℕ) : ℝ) /
        ((w (φ n)).scale : ℝ)) atTop (nhds (2 * A)) := by
  let y := fun n => q * ⌊((w (φ n)).scale : ℝ) * A / q⌋₊ + r
  have hy := w.grid_endpoint_tendsto hφ hq r (by linarith : 0 ≤ A)
  have htarget := (hy.const_mul 2).sub haRatio
  have hevent : (fun n => ((2 * y n - a n : ℕ) : ℝ) / (w (φ n)).scale) =ᶠ[atTop]
      (fun n => 2 * ((y n : ℝ) / (w (φ n)).scale) - (a n : ℝ) / (w (φ n)).scale) := by
    filter_upwards [w.grid_endpoint_ge_scale_eventually hφ hq r hA] with n hn
    have ha : a n ≤ 2 * y n := by dsimp [y]; have := haN n; omega
    rw [Nat.cast_sub ha]
    push_cast
    ring
  have hraw : Tendsto (fun n => ((2 * y n - a n : ℕ) : ℝ) / (w (φ n)).scale) atTop (nhds (2 * A)) := by
    apply Tendsto.congr' hevent.symm
    simpa only [sub_zero] using htarget
  exact scaled_nat_div_tendsto (w.scale_tendsto.comp hφ.tendsto_atTop) (q * 2) (by omega) hraw


/-- A fixed old-anchor residue sends each constant source density below its reflected density. -/
theorem ConstantResidueProfileLimits.reflection_le
    {ratio : ℝ} {w : NearFullWindows ratio} {b : ∀ q : ℕ, Fin q → ℝ} {φ : ℕ → ℕ}
    (h : ConstantResidueProfileLimits w b φ) (hφ : StrictMono φ)
    (q : ℕ) [NeZero q] (anchor : ZMod (q * 2)) (a : ℕ → ℕ)
    (haMem : ∀ n, a n ∈ (w (φ n)).points) (haN : ∀ n, a n < (w (φ n)).scale)
    (haBefore : ∀ n x, (w (φ n)).scale ≤ x → x ∈ (w (φ n)).points →
      (w (φ n)).rank (a n) < (w (φ n)).rank x)
    (haRatio : Tendsto (fun n => (a n : ℝ) / (w (φ n)).scale) atTop (nhds 0))
    (haStable : ∀ᶠ n in atTop, (a n : ZMod (q * 2)) = anchor)
    {A B : ℝ} (hA : 1 < A) (hAB : A < B) (hB : 2 * B < ratio) :
    ∀ r : Fin q, b q r ≤ residueDensity b (q * 2) (2 * (r.val : ZMod (q * 2)) - anchor) := by
  intro r
  let p := q * 2
  let target : ZMod p := 2 * (r.val : ZMod p) - anchor
  let s : Fin p := ⟨target.val, ZMod.val_lt target⟩
  have hq : 0 < q := NeZero.pos q
  have hp : 0 < p := by dsimp [p]; omega
  have hsCast : (s.val : ZMod p) = target := ZMod.natCast_zmod_val target
  let N := fun n => (w (φ n)).scale
  let lo := fun n => ⌊(N n : ℝ) * A / q⌋₊
  let hi := fun n => ⌊(N n : ℝ) * B / q⌋₊
  let lower := fun n => (2 * (q * lo n + r.val) - a n) / p
  let upper := fun n => (2 * (q * hi n + r.val) - a n) / p
  let C := fun n => ∑ k ∈ Finset.Ico (lo n) (hi n), (w (φ n)).mark (q * k + r.val)
  let T := fun n => ∑ k ∈ Finset.Ico (lower n) (upper n), (w (φ n)).mark (p * k + s.val)
  let H := fun n => (missingCount (w (φ n)).points (N n) ⌊ratio * N n⌋₊ : ℝ)
  have hN : ∀ n, (0 : ℝ) < N n := by
    intro n
    exact_mod_cast (show 0 < N n by dsimp [N]; have := (w (φ n)).scale_lower; omega)
  have hindex : ∀ n, lo n ≤ hi n := fun n => Nat.floor_mono (by dsimp [N]; gcongr)
  have hstart := w.grid_endpoint_ge_scale_eventually hφ hq r.val hA
  have hEndRatio := w.grid_endpoint_tendsto hφ hq r.val (by linarith : 0 ≤ B)
  have hstop : ∀ᶠ n in atTop, 2 * (q * hi n + r.val) - a n ≤ ⌊ratio * N n⌋₊ + 1 := by
    filter_upwards [(tendsto_order.mp (hEndRatio.const_mul 2)).2 ratio hB] with n hn
    have hnum : (2 : ℝ) * (q * hi n + r.val : ℕ) < ratio * N n := by
      apply (div_lt_iff₀ (hN n)).mp
      simpa only [hi, N, mul_div_assoc] using hn
    have hnat : 2 * (q * hi n + r.val) ≤ ⌊ratio * N n⌋₊ := by
      apply Nat.le_floor
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnum.le
    omega
  have hraw : ∀ᶠ n in atTop, C n ≤ T n + H n := by
    filter_upwards [hstart, hstop, haStable] with n hnstart hnstop hnstable
    have hres : 2 * (r.val : ZMod (q * 2)) - (a n : ZMod (q * 2)) = (s.val : ZMod (q * 2)) := by
      rw [hnstable, hsCast]
    exact (w (φ n)).reflection_grid_sum_le (haMem n) (haN n) (haBefore n) hq r.isLt
      (hindex n) s.isLt hres hnstart hnstop
  have hClim : Tendsto (fun n => (q : ℝ) / N n * C n) atTop (nhds ((B - A) * b q r)) := by
    exact w.residue_grid_counts_tendsto hφ hq r.val (by linarith) hAB.le
      (h.interval q r hA.le (by linarith) hAB.le)
  have horder : ∀ n, lower n ≤ upper n := by
    intro n
    apply Nat.div_le_div_right
    apply Nat.sub_le_sub_right
    exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left q (hindex n)) r.val)
  have hleft := w.reflected_grid_endpoint_tendsto hφ hq r.val a haN haRatio hA
  have hright := w.reflected_grid_endpoint_tendsto hφ hq r.val a haN haRatio (show 1 < B by linarith)
  have hTlim : Tendsto (fun n => (p : ℝ) / N n * T n) atTop
      (nhds ((2 * B - 2 * A) * b p s)) := by
    exact w.residue_grid_moving_counts_tendsto φ hp s.val (by linarith)
      (h.interval p s (by linarith) hB.le (by linarith)) lower upper horder hleft hright
  have hHlim : Tendsto (fun n => H n / N n) atTop (nhds 0) :=
    w.missing_ratio_tendsto.comp hφ.tendsto_atTop
  have hscaled : ∀ᶠ n in atTop, (q : ℝ) / N n * C n ≤
      ((p : ℝ) / N n * T n) / 2 + (q : ℝ) * (H n / N n) := by
    filter_upwards [hraw] with n hn
    have hm := mul_le_mul_of_nonneg_left hn (show 0 ≤ (q : ℝ) / N n by positivity)
    calc
      _ ≤ (q : ℝ) / N n * (T n + H n) := hm
      _ = ((p : ℝ) / N n * T n) / 2 + (q : ℝ) * (H n / N n) := by dsimp [p]; push_cast; ring
  have hrightLim : Tendsto (fun n => ((p : ℝ) / N n * T n) / 2 + (q : ℝ) * (H n / N n)) atTop
      (nhds (((2 * B - 2 * A) * b p s) / 2)) := by
    simpa only [mul_zero, add_zero] using (hTlim.div_const 2).add (hHlim.const_mul (q : ℝ))
  have hbound := le_of_tendsto_of_tendsto hClim hrightLim hscaled
  have hfinal : b q r ≤ b p s := by
    by_contra hnot
    have hp' := mul_pos (sub_pos.mpr hAB) (sub_pos.mpr (lt_of_not_ge hnot))
    nlinarith only [hbound, hp']
  rw [residueDensity_eq_val]
  exact hfinal


/-- The two actual old anchors give the two reflected residue inequalities. -/
theorem ConstantResidueProfileLimits.reflection_inequalities
    {ratio : ℝ} {w : NearFullWindows ratio} {b : ∀ q : ℕ, Fin q → ℝ} {φ : ℕ → ℕ}
    (h : ConstantResidueProfileLimits w b φ) (hφ : StrictMono φ) (hratio : 2 < ratio)
    (q : ℕ) [NeZero q] (anchor : ZMod (q * 2))
    (hstable : ∀ᶠ n in atTop, ((w (φ n)).anchor : ZMod (q * 2)) = anchor) :
    (∀ r : Fin q, b q r ≤ residueDensity b (q * 2) (2 * (r.val : ZMod (q * 2)) - anchor)) ∧
    (∀ r : Fin q, b q r ≤ residueDensity b (q * 2) (2 * (r.val : ZMod (q * 2)) - anchor - 1)) := by
  let A : ℝ := (ratio + 2) / 4
  let B : ℝ := (3 * ratio + 2) / 8
  have hA : 1 < A := by dsimp [A]; linarith
  have hAB : A < B := by dsimp [A, B]; linarith
  have hB : 2 * B < ratio := by dsimp [B]; linarith
  have hscale : Tendsto (fun n => ((w (φ n)).scale : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (w.scale_tendsto.comp hφ.tendsto_atTop)
  have haRatio : Tendsto (fun n => ((w (φ n)).anchor : ℝ) / (w (φ n)).scale) atTop (nhds 0) :=
    w.anchor_ratio_tendsto.comp hφ.tendsto_atTop
  have haSuccRatio : Tendsto (fun n => (((w (φ n)).anchor + 1 : ℕ) : ℝ) / (w (φ n)).scale)
      atTop (nhds 0) := by
    have ht := haRatio.add (hscale.const_div_atTop (1 : ℝ))
    convert ht using 1
    · funext n
      push_cast
      ring
    · norm_num
  have hstableSucc : ∀ᶠ n in atTop, (((w (φ n)).anchor + 1 : ℕ) : ZMod (q * 2)) = anchor + 1 := by
    filter_upwards [hstable] with n hn
    simp only [Nat.cast_add, Nat.cast_one, hn]
  refine ⟨h.reflection_le hφ q anchor (fun n => (w (φ n)).anchor)
    (fun n => (w (φ n)).anchor_mem) (fun n => (w (φ n)).anchor_lt_scale)
    (fun n x hx hxS => ((w (φ n)).anchors_before x hx hxS).1)
    haRatio hstable hA hAB hB, ?_⟩
  have hs := h.reflection_le hφ q (anchor + 1) (fun n => (w (φ n)).anchor + 1)
    (fun n => (w (φ n)).anchor_succ_mem) (fun n => (w (φ n)).anchor_succ_lt_scale)
    (fun n x hx hxS => ((w (φ n)).anchors_before x hx hxS).2)
    haSuccRatio hstableSucc hA hAB hB
  intro r
  have hr := hs r
  rw [show 2 * (r.val : ZMod (q * 2)) - (anchor + 1) = 2 * (r.val : ZMod (q * 2)) - anchor - 1 by ring] at hr
  exact hr

theorem ConstantResidueProfileLimits.half_of_stable_anchor
    {ratio : ℝ} {w : NearFullWindows ratio} {b : ∀ q : ℕ, Fin q → ℝ} {φ : ℕ → ℕ}
    (h : ConstantResidueProfileLimits w b φ) (hφ : StrictMono φ) (hratio : 2 < ratio)
    (hhalf : b 1 0 = 1 / 2) (q : ℕ) [NeZero q] (anchor : ZMod (q * 2))
    (hstable : ∀ᶠ n in atTop, ((w (φ n)).anchor : ZMod (q * 2)) = anchor) :
    ∀ r : Fin q, b q r = 1 / 2 := by
  obtain ⟨hleft, hright⟩ := h.reflection_inequalities hφ hratio q anchor hstable
  exact h.half_of_reflections hφ (by linarith) hhalf q anchor hleft hright

end
end Erdos197Density

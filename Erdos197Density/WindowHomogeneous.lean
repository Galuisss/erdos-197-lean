import Erdos197Density.WindowCounts
import Erdos197Density.WindowLimits
import Erdos197Density.WindowTranslation

/-! Translation samples inside nearly full windows. -/

namespace Erdos197Density

open Filter
open scoped Topology

theorem translation_grid_geometry (N q r L u : ℕ) (A B D ratio : ℝ)
    (hN : 0 < N) (hq : 0 < q) (hL : 3 * u < L) (hD : 0 < D)
    (hA : 1 < A - 3 * D) (hAB : A ≤ B)
    (hlower : (q : ℝ) ≤ (N : ℝ) * (A - 3 * D - 1))
    (hupper : (r : ℝ) + 1 ≤ (N : ℝ) * (ratio - B - 3 * D))
    (hstep : (q : ℝ) * (L - u : ℕ) ≤ (N : ℝ) * D) :
    let a := ⌊(N : ℝ) * A / q⌋₊
    let b := ⌊(N : ℝ) * B / q⌋₊
    let d := ⌊(N : ℝ) * D / (q * (L - u) : ℕ)⌋₊
    0 < d ∧ L * d ≤ a ∧ L * d ≤ b ∧
      N ≤ q * (a - L * d) + r ∧
      q * (b - L * d) + r + 3 * L * (q * d) ≤ ⌊ratio * N⌋₊ := by
  let a := ⌊(N : ℝ) * A / q⌋₊
  let b := ⌊(N : ℝ) * B / q⌋₊
  let d := ⌊(N : ℝ) * D / (q * (L - u) : ℕ)⌋₊
  change 0 < d ∧ L * d ≤ a ∧ L * d ≤ b ∧
    N ≤ q * (a - L * d) + r ∧ q * (b - L * d) + r + 3 * L * (q * d) ≤ ⌊ratio * N⌋₊
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hLu : 0 < L - u := by omega
  have hperiod : (0 : ℝ) < (q * (L - u) : ℕ) := by exact_mod_cast Nat.mul_pos hq hLu
  have hstep' : (q * (L - u) : ℕ) ≤ (N : ℝ) * D := by
    simpa only [Nat.cast_mul] using hstep
  have hd : 0 < d := by
    have hone : 1 ≤ (N : ℝ) * D / (q * (L - u) : ℕ) :=
      (one_le_div hperiod).mpr hstep'
    have hnat : (1 : ℕ) ≤ ⌊(N : ℝ) * D / (q * (L - u) : ℕ)⌋₊ :=
      Nat.le_floor (by simpa only [Nat.cast_one] using hone)
    exact hnat
  have hdhigh : (q : ℝ) * (L - u : ℕ) * d ≤ (N : ℝ) * D := by
    have hf := Nat.floor_le (by positivity : 0 ≤ (N : ℝ) * D / (q * (L - u) : ℕ))
    have hh := (le_div_iff₀ hperiod).mp hf
    dsimp [d]
    simpa only [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using hh
  have hlength : (2 : ℝ) * L ≤ 3 * (L - u : ℕ) := by
    exact_mod_cast (show 2 * L ≤ 3 * (L - u) from by omega)
  have hscaled : 2 * ((q : ℝ) * L * d) ≤ 3 * ((N : ℝ) * D) := by
    have hm := mul_le_mul_of_nonneg_right hlength
      (mul_nonneg hqR.le (show (0 : ℝ) ≤ d from Nat.cast_nonneg d))
    nlinarith [hdhigh]
  have hApos : 0 ≤ A := by linarith
  have hBpos : 0 ≤ B := hApos.trans hAB
  have ha := (floor_scaled_eq_iff hN hq hApos).mp
    (show ⌊(N : ℝ) * A / q⌋₊ = a from rfl)
  have hb := (floor_scaled_eq_iff hN hq hBpos).mp
    (show ⌊(N : ℝ) * B / q⌋₊ = b from rfl)
  have halow : (N : ℝ) * A - q < (q : ℝ) * a := by
    have := (lt_div_iff₀ hNR).mp ha.2
    nlinarith
  have hbhigh : (q : ℝ) * b ≤ (N : ℝ) * B := by
    have := (div_le_iff₀ hNR).mp hb.1
    nlinarith
  have hlow : (N : ℝ) + (q : ℝ) * L * d ≤ (q : ℝ) * a := by
    nlinarith [mul_pos hNR hD]
  have hnatlow : N + q * (L * d) ≤ q * a := by
    have hh : N + q * L * d ≤ q * a := by exact_mod_cast hlow
    simpa only [mul_assoc] using hh
  have had : L * d ≤ a := Nat.le_of_mul_le_mul_left
    ((Nat.le_add_left (q * (L * d)) N).trans hnatlow) hq
  have hab : a ≤ b := Nat.floor_mono (by gcongr)
  have hbd : L * d ≤ b := had.trans hab
  refine ⟨hd, had, hbd, ?_, ?_⟩
  · have he : q * (a - L * d) + q * (L * d) = q * a := by
      rw [← mul_add, Nat.sub_add_cancel had]
    omega
  · have hcast : ((q * (b - L * d) + r + 3 * L * (q * d) : ℕ) : ℝ) ≤ ratio * N := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hbd]
      norm_num only [Nat.cast_ofNat]
      nlinarith only [hbhigh, hscaled, hupper]
    exact Nat.le_floor hcast

theorem NearFullWindows.translation_grid_eventually {ratio : ℝ}
    (w : NearFullWindows ratio) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (q r L u : ℕ) (A B D : ℝ) (hq : 0 < q) (hL : 3 * u < L) (hD : 0 < D)
    (hA : 1 < A - 3 * D) (hAB : A ≤ B) (hB : B + 3 * D < ratio) :
    ∀ᶠ n in atTop,
      let N := (w (φ n)).scale
      let a := ⌊(N : ℝ) * A / q⌋₊
      let b := ⌊(N : ℝ) * B / q⌋₊
      let d := ⌊(N : ℝ) * D / (q * (L - u) : ℕ)⌋₊
      0 < d ∧ L * d ≤ a ∧ L * d ≤ b ∧
        N ≤ q * (a - L * d) + r ∧
        q * (b - L * d) + r + 3 * L * (q * d) ≤ ⌊ratio * N⌋₊ := by
  have hscale : Tendsto (fun n => ((w (φ n)).scale : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (w.scale_tendsto.comp hφ.tendsto_atTop)
  have hmarginA : 0 < A - 3 * D - 1 := by linarith
  have hmarginB : 0 < ratio - B - 3 * D := by linarith
  have heA := hscale.eventually (eventually_ge_atTop ((q : ℝ) / (A - 3 * D - 1)))
  have heB := hscale.eventually (eventually_ge_atTop (((r : ℝ) + 1) / (ratio - B - 3 * D)))
  have heD := hscale.eventually (eventually_ge_atTop (((q : ℝ) * (L - u : ℕ)) / D))
  filter_upwards [heA, heB, heD] with n hnA hnB hnD
  have hN : 0 < (w (φ n)).scale := by have := (w (φ n)).scale_lower; omega
  exact translation_grid_geometry (w (φ n)).scale q r L u A B D ratio hN hq hL hD hA hAB
    ((div_le_iff₀ hmarginA).mp hnA) ((div_le_iff₀ hmarginB).mp hnB) ((div_le_iff₀ hD).mp hnD)

theorem AnchoredWindow.translation_grid_comparison {ratio : ℝ} {i : ℕ}
    (w : AnchoredWindow ratio i) (q r L u k a b d : ℕ)
    (hq : 0 < q) (hr : r < q) (hd : 0 < d) (hk : 2 ^ k ≤ L) (hu : u ≤ L)
    (ha : L * d ≤ a) (hb : L * d ≤ b)
    (hleft : w.scale ≤ q * (a - L * d) + r)
    (hright : q * (b - L * d) + r + 3 * L * (q * d) ≤ ⌊ratio * w.scale⌋₊) :
    let T := (Finset.Ico (q * (a - L * d) + r) (q * (b - L * d) + r)).filter
      (fun x => x % q = r)
    let C := ∑ j ∈ Finset.Ico a b, w.mark (q * j + r)
    let D := ∑ j ∈ Finset.Ico (a + (L - u) * d) (b + (L - u) * d), w.mark (q * j + r)
    let error := (T.card : ℝ) * ((u / (2 ^ k) : ℕ) + (2 ^ k : ℕ)) +
      (u : ℝ) * ((3 * L + 1) * (missingCount w.points w.scale ⌊ratio * w.scale⌋₊ : ℝ)) +
        2 * (u : ℝ) * ((q * d : ℕ) * u)
    (u : ℝ) * C ≤ u * D + error ∧ (u : ℝ) * D ≤ u * C + error := by
  classical
  let x₀ := q * (a - L * d) + r
  let x₁ := q * (b - L * d) + r
  let step := q * d
  let T := (Finset.Ico x₀ x₁).filter (fun x => x % q = r)
  let H := (Finset.Icc w.scale ⌊ratio * w.scale⌋₊).filter (· ∈ positiveComplement w.points)
  have hcutleft : x₀ + step * L = q * a + r := by
    calc
      _ = q * ((a - L * d) + L * d) + r := by dsimp [x₀, step]; ring
      _ = _ := by rw [Nat.sub_add_cancel ha]
  have hcutright : x₁ + step * L = q * b + r := by
    calc
      _ = q * ((b - L * d) + L * d) + r := by dsimp [x₁, step]; ring
      _ = _ := by rw [Nat.sub_add_cancel hb]
  have hshift : 2 * L - u = L + (L - u) := by omega
  have hlastleft : x₀ + step * (2 * L - u) = q * (a + (L - u) * d) + r := by
    rw [hshift, mul_add, ← add_assoc, hcutleft]
    dsimp [step]
    ring
  have hlastright : x₁ + step * (2 * L - u) = q * (b + (L - u) * d) + r := by
    rw [hshift, mul_add, ← add_assoc, hcutright]
    dsimp [step]
    ring
  have hinterval : ∀ c, c ≤ 3 * L →
      w.scale ≤ x₀ + step * c ∧ x₁ + step * c ≤ ⌊ratio * w.scale⌋₊ + 1 := by
    intro c hc
    have hm := Nat.mul_le_mul_left step hc
    have hh : x₁ + 3 * L * step ≤ ⌊ratio * w.scale⌋₊ := hright
    have hl : w.scale ≤ x₀ := hleft
    constructor
    · omega
    · nlinarith
  have hhit : ∀ x ∈ T, ∀ j, j ≤ 3 * L → x + step * j ∉ w.points → x + step * j ∈ H := by
    intro x hx j hj hnot
    obtain ⟨hx, _hxr⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx₀, hx₁⟩ := Finset.mem_Ico.mp hx
    have hbd := hinterval j hj
    have hnlo : w.scale ≤ x + step * j := by omega
    have hnhi : x + step * j ≤ ⌊ratio * w.scale⌋₊ := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnlo, hnhi⟩,
      ⟨by change 1 ≤ x + step * j; have := w.scale_lower; omega, hnot⟩⟩
  have hc : Set.Ico L (L + u) ⊆ Set.Ico L (2 * L) := by
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := hj
    exact ⟨hj₁, by omega⟩
  have he : Set.Ico (2 * L - u) (2 * L - u + u) ⊆ Set.Ico L (2 * L) := by
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := hj
    exact ⟨by omega, by omega⟩
  have hcomp := sampled_residue_count_comparison w.admissible H w.halfCut x₀ x₁ q r step L k
    L (2 * L - u) u (Nat.mul_pos hq hd) (dvd_mul_right q d) hk hc he hhit
  dsimp only at hcomp
  rw [hcutleft, hcutright, hlastleft, hlastright] at hcomp
  have hC := w.residue_grid_prefix_count_eq hq hr a b
    (by simpa only [hcutleft] using (hinterval L (by omega)).1)
    (by simpa only [hcutright] using (hinterval L (by omega)).2)
  have hD := w.residue_grid_prefix_count_eq hq hr (a + (L - u) * d) (b + (L - u) * d)
    (by simpa only [hlastleft] using (hinterval (2 * L - u) (by omega)).1)
    (by simpa only [hlastright] using (hinterval (2 * L - u) (by omega)).2)
  have hH : H.card = missingCount w.points w.scale ⌊ratio * w.scale⌋₊ := by
    have hN : 1 ≤ w.scale := by have := w.scale_lower; omega
    simp only [H, missingCount, intervalCount, max_eq_right hN]
  have hreal := And.intro ((Nat.cast_le (α := ℝ)).mpr hcomp.1) ((Nat.cast_le (α := ℝ)).mpr hcomp.2)
  push_cast at hreal
  rw [hC, hD, hH] at hreal
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hreal

theorem scaled_count_comparison_limit (q u e M : ℝ) (hq : 0 < q) (hu : 0 < u)
    (N C D W H step : ℕ → ℝ) (c d width stepLimit : ℝ)
    (hN : ∀ᶠ n in atTop, 0 < N n)
    (hineq : ∀ᶠ n in atTop,
      u * C n ≤ u * D n + W n * e + u * M * H n + 2 * u * (step n * u))
    (hC : Tendsto (fun n => q / N n * C n) atTop (nhds c))
    (hD : Tendsto (fun n => q / N n * D n) atTop (nhds d))
    (hW : Tendsto (fun n => W n / N n) atTop (nhds width))
    (hH : Tendsto (fun n => H n / N n) atTop (nhds 0))
    (hstep : Tendsto (fun n => step n / N n) atTop (nhds stepLimit)) :
    c ≤ d + (q * e / u) * width + 2 * q * u * stepLimit := by
  have hpoint : ∀ᶠ n in atTop,
      q / N n * C n ≤ q / N n * D n + (q * e / u) * (W n / N n) +
        q * M * (H n / N n) + 2 * q * u * (step n / N n) := by
    filter_upwards [hN, hineq] with n hn hi
    have hm := mul_le_mul_of_nonneg_left hi (show 0 ≤ q / (u * N n) from by positivity)
    have hl : q / (u * N n) * (u * C n) = q / N n * C n := by
      field_simp
    have hr : q / (u * N n) *
        (u * D n + W n * e + u * M * H n + 2 * u * (step n * u)) =
        q / N n * D n + (q * e / u) * (W n / N n) +
          q * M * (H n / N n) + 2 * q * u * (step n / N n) := by
      field_simp
    rwa [hl, hr] at hm
  have hright := ((hD.add (hW.const_mul (q * e / u))).add
    (hH.const_mul (q * M))).add (hstep.const_mul (2 * q * u))
  have hlimit := le_of_tendsto_of_tendsto hC hright hpoint
  simpa only [mul_zero, add_zero] using hlimit

theorem NearFullWindows.translation_step_tendsto {ratio : ℝ} (w : NearFullWindows ratio)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (q L u : ℕ) (hq : 0 < q) (hLu : u < L)
    (D : ℝ) (hD : 0 ≤ D) :
    Tendsto (fun n =>
      ((q * ⌊((w (φ n)).scale : ℝ) * D / (q * (L - u) : ℕ)⌋₊ : ℕ) : ℝ) /
        (w (φ n)).scale) atTop (nhds (D / (L - u : ℕ))) := by
  have hp : 0 < q * (L - u) := Nat.mul_pos hq (by omega)
  have hscaled := w.scaled_floor_tendsto hφ hp hD
  have hscaled' := hscaled.div_const ((L - u : ℕ) : ℝ)
  have heq : (fun n =>
      ((q * ⌊((w (φ n)).scale : ℝ) * D / (q * (L - u) : ℕ)⌋₊ : ℕ) : ℝ) /
        (w (φ n)).scale) =
      (fun n => ((q * (L - u) : ℕ) : ℝ) *
        ⌊((w (φ n)).scale : ℝ) * D / (q * (L - u) : ℕ)⌋₊ /
          (w (φ n)).scale / (L - u : ℕ)) := by
    funext n
    have hN : (0 : ℝ) < (w (φ n)).scale := by
      exact_mod_cast (show 0 < (w (φ n)).scale from by have := (w (φ n)).scale_lower; omega)
    have hdiff : (0 : ℝ) < (L - u : ℕ) := by exact_mod_cast (show 0 < L - u from by omega)
    push_cast
    field_simp
  rw [heq]
  exact hscaled'

theorem NearFullWindows.translation_width_tendsto {ratio : ℝ} (w : NearFullWindows ratio)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {q : ℕ} (hq : 0 < q)
    {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    Tendsto (fun n =>
      (q : ℝ) * (⌊((w (φ n)).scale : ℝ) * B / q⌋₊ -
        ⌊((w (φ n)).scale : ℝ) * A / q⌋₊ : ℕ) / (w (φ n)).scale)
      atTop (nhds (B - A)) := by
  have hleft := w.scaled_floor_tendsto hφ hq hA
  have hright := w.scaled_floor_tendsto hφ hq (hA.trans hAB)
  have heq : (fun n =>
      (q : ℝ) * (⌊((w (φ n)).scale : ℝ) * B / q⌋₊ -
        ⌊((w (φ n)).scale : ℝ) * A / q⌋₊ : ℕ) / (w (φ n)).scale) =
      (fun n => (q : ℝ) * ⌊((w (φ n)).scale : ℝ) * B / q⌋₊ / (w (φ n)).scale -
        (q : ℝ) * ⌊((w (φ n)).scale : ℝ) * A / q⌋₊ / (w (φ n)).scale) := by
    funext n
    rw [Nat.cast_sub (Nat.floor_mono (by gcongr))]
    ring
  rw [heq]
  exact hright.sub hleft

end Erdos197Density

import Erdos197Density.WindowHomogeneous

/-! Passing the finite translation comparison to profile limits. -/

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

private theorem residue_start_card_le (q r a b s : ℕ) (hs : s ≤ a) (hab : a ≤ b) :
    ((Finset.Ico (q * (a - s) + r) (q * (b - s) + r)).filter
      (fun x => x % q = r)).card ≤ q * (b - a) := by
  have he : q * (a - s) + r + q * (b - a) = q * (b - s) + r := by
    calc
      _ = q * ((a - s) + (b - a)) + r := by ring
      _ = _ := by congr 2; omega
  have hc := Finset.card_filter_le
    (Finset.Ico (q * (a - s) + r) (q * (b - s) + r)) (fun x => x % q = r)
  rw [Nat.card_Ico] at hc
  omega

theorem NearFullWindows.translation_profile_limit_bound {ratio : ℝ}
    (w : NearFullWindows ratio) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (q r L u k : ℕ) (hq : 0 < q) (hr : r < q) (hu : 0 < u) (hL : 3 * u < L)
    (hk : 2 ^ k ≤ L) (A B D c d : ℝ) (hD : 0 < D)
    (hA : 1 < A - 3 * D) (hAB : A ≤ B) (hB : B + 3 * D < ratio)
    (hC : Tendsto (fun n => ∫ t in Set.Ico A B, (w (φ n)).residueProfile q r t)
      atTop (nhds c))
    (hDlim : Tendsto (fun n => ∫ t in Set.Ico (A + D) (B + D), (w (φ n)).residueProfile q r t)
      atTop (nhds d)) :
    |c - d| ≤ (q : ℝ) * ((u / (2 ^ k) : ℕ) + (2 ^ k : ℕ)) / u * (B - A) +
      2 * (q : ℝ) * u * (D / (L - u : ℕ)) := by
  classical
  let N := fun n => (w (φ n)).scale
  let a := fun n => ⌊(N n : ℝ) * A / q⌋₊
  let b := fun n => ⌊(N n : ℝ) * B / q⌋₊
  let step := fun n => ⌊(N n : ℝ) * D / (q * (L - u) : ℕ)⌋₊
  let C := fun n => ∑ j ∈ Finset.Ico (a n) (b n), (w (φ n)).mark (q * j + r)
  let E := fun n => ∑ j ∈ Finset.Ico (a n + (L - u) * step n) (b n + (L - u) * step n),
    (w (φ n)).mark (q * j + r)
  let W := fun n => (q : ℝ) * (b n - a n : ℕ)
  let H := fun n => (missingCount (w (φ n)).points (N n) ⌊ratio * N n⌋₊ : ℝ)
  let e : ℝ := (u / (2 ^ k) : ℕ) + (2 ^ k : ℕ)
  let M : ℝ := 3 * L + 1
  have hApos : 0 ≤ A := by linarith
  have hLu : u < L := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hab : ∀ n, a n ≤ b n := fun n => Nat.floor_mono (by dsimp [N]; gcongr)
  have hgeom := w.translation_grid_eventually hφ q r L u A B D hq hL hD hA hAB hB
  have hraw : ∀ᶠ n in atTop,
      (u : ℝ) * C n ≤ u * E n + W n * e + u * M * H n +
        2 * (u : ℝ) * ((q * step n : ℕ) * u) ∧
      (u : ℝ) * E n ≤ u * C n + W n * e + u * M * H n +
        2 * (u : ℝ) * ((q * step n : ℕ) * u) := by
    filter_upwards [hgeom] with n hn
    obtain ⟨hs, hsa, hsb, hleft, hright⟩ := hn
    have hfinite := (w (φ n)).translation_grid_comparison q r L u k (a n) (b n) (step n)
      hq hr hs hk (by omega) hsa hsb hleft hright
    have hwidth := residue_start_card_le q r (a n) (b n) (L * step n) hsa (hab n)
    have hwidthR :
        (((Finset.Ico (q * (a n - L * step n) + r) (q * (b n - L * step n) + r)).filter
          (fun x => x % q = r)).card : ℝ) ≤ W n := by
      dsimp [W]
      exact_mod_cast hwidth
    have herror := mul_le_mul_of_nonneg_right hwidthR (show 0 ≤ e from by dsimp [e]; positivity)
    have hfirst : (u : ℝ) * C n ≤ u * E n +
        (((Finset.Ico (q * (a n - L * step n) + r) (q * (b n - L * step n) + r)).filter
          (fun x => x % q = r)).card : ℝ) * e + u * M * H n +
        2 * (u : ℝ) * ((q * step n : ℕ) * u) := by
      simpa only [C, E, H, M, e, N, add_assoc, mul_assoc] using hfinite.1
    have hsecond : (u : ℝ) * E n ≤ u * C n +
        (((Finset.Ico (q * (a n - L * step n) + r) (q * (b n - L * step n) + r)).filter
          (fun x => x % q = r)).card : ℝ) * e + u * M * H n +
        2 * (u : ℝ) * ((q * step n : ℕ) * u) := by
      simpa only [C, E, H, M, e, N, add_assoc, mul_assoc] using hfinite.2
    constructor <;> linarith only [hfirst, hsecond, herror]
  have hClim : Tendsto (fun n => (q : ℝ) / N n * C n) atTop (nhds c) :=
    w.residue_grid_counts_tendsto hφ hq r hApos hAB hC
  have hshift := w.scaled_floor_tendsto hφ (Nat.mul_pos hq (by omega : 0 < L - u)) hD.le
  have hleft := w.scaled_floor_tendsto hφ hq hApos
  have hright := w.scaled_floor_tendsto hφ hq (hApos.trans hAB)
  have hleft' : Tendsto (fun n =>
      (q : ℝ) * (a n + (L - u) * step n : ℕ) / N n) atTop (nhds (A + D)) := by
    convert hleft.add hshift using 1
    funext n
    dsimp [a, step, N]
    push_cast
    ring
  have hright' : Tendsto (fun n =>
      (q : ℝ) * (b n + (L - u) * step n : ℕ) / N n) atTop (nhds (B + D)) := by
    convert hright.add hshift using 1
    funext n
    dsimp [b, step, N]
    push_cast
    ring
  have hElim : Tendsto (fun n => (q : ℝ) / N n * E n) atTop (nhds d) :=
    w.residue_grid_moving_counts_tendsto φ hq r (by linarith) hDlim
      (fun n => a n + (L - u) * step n) (fun n => b n + (L - u) * step n)
      (fun n => Nat.add_le_add_right (hab n) _) hleft' hright'
  have hWlim : Tendsto (fun n => W n / N n) atTop (nhds (B - A)) :=
    w.translation_width_tendsto hφ hq hApos hAB
  have hHlim : Tendsto (fun n => H n / N n) atTop (nhds 0) :=
    w.missing_ratio_tendsto.comp hφ.tendsto_atTop
  have hstepLim : Tendsto (fun n => ((q * step n : ℕ) : ℝ) / N n)
      atTop (nhds (D / (L - u : ℕ))) := w.translation_step_tendsto hφ q L u hq hLu D hD.le
  have hN : ∀ᶠ n in atTop, (0 : ℝ) < N n := Eventually.of_forall (fun n => by
    exact_mod_cast (show 0 < N n from by dsimp [N]; have := (w (φ n)).scale_lower; omega))
  have hbound₁ := scaled_count_comparison_limit q u e M hqR huR
    (fun n => (N n : ℝ)) C E W H (fun n => (q * step n : ℕ)) c d (B - A) (D / (L - u : ℕ))
    hN (hraw.mono fun _ hn => hn.1) hClim hElim hWlim hHlim hstepLim
  have hbound₂ := scaled_count_comparison_limit q u e M hqR huR
    (fun n => (N n : ℝ)) E C W H (fun n => (q * step n : ℕ)) d c (B - A) (D / (L - u : ℕ))
    hN (hraw.mono fun _ hn => hn.2) hElim hClim hWlim hHlim hstepLim
  exact abs_le.mpr ⟨by linarith only [hbound₂], by linarith only [hbound₁]⟩

theorem NearFullWindows.translation_profile_limit_eq {ratio : ℝ}
    (w : NearFullWindows ratio) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (q r : ℕ) (hq : 0 < q) (hr : r < q)
    (A B D c d : ℝ) (hD : 0 < D)
    (hA : 1 < A - 3 * D) (hAB : A ≤ B) (hB : B + 3 * D < ratio)
    (hC : Tendsto (fun n => ∫ t in Set.Ico A B, (w (φ n)).residueProfile q r t)
      atTop (nhds c))
    (hDlim : Tendsto (fun n => ∫ t in Set.Ico (A + D) (B + D), (w (φ n)).residueProfile q r t)
      atTop (nhds d)) : c = d := by
  let K := 2 * (q : ℝ) * ((B - A) + D)
  have hbound : ∀ k, 1 ≤ k → |c - d| ≤ K / (2 ^ k : ℕ) := by
    intro k hk
    let Q := 2 ^ k
    let u := Q ^ 2
    let L := Q ^ 4
    have hQ : 2 ≤ Q := by
      simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk)
    have hQpos : 0 < Q := by omega
    have hQ4 : 4 ≤ u := by dsimp [u]; nlinarith
    have hQu : Q ≤ u := by dsimp [u]; nlinarith
    have hLdef : L = u * u := by dsimp [L, u]; ring
    have hmult := Nat.mul_le_mul_right u hQ4
    have hL : 3 * u < L := by nlinarith only [hLdef, hmult, hQ4]
    have huL : u ≤ L := by omega
    have hQL : 2 ^ k ≤ L := hQu.trans huL
    have hdiff : 0 < L - u := by omega
    have hudiv : u / Q = Q := by simpa only [u, pow_two] using Nat.mul_div_cancel Q hQpos
    have hquad : Q + 1 ≤ u := by dsimp [u]; nlinarith
    have hprod := Nat.mul_le_mul_left u hquad
    have hden : u * Q ≤ L - u := by
      have hh := Nat.sub_add_cancel huL
      nlinarith only [hprod, hLdef, hh]
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQpos
    have huR : (0 : ℝ) < u := by exact_mod_cast (show 0 < u from by omega)
    have hdenR : (0 : ℝ) < (L - u : ℕ) := by exact_mod_cast hdiff
    have hratio : (u : ℝ) / (L - u : ℕ) ≤ 1 / Q := by
      apply (div_le_div_iff₀ hdenR hQR).mpr
      simpa only [one_mul] using (show (u : ℝ) * Q ≤ (L - u : ℕ) from by exact_mod_cast hden)
    have hfinite := w.translation_profile_limit_bound hφ q r L u k hq hr (by omega) hL hQL
      A B D c d hD hA hAB hB hC hDlim
    have hfirst : (q : ℝ) * ((u / (2 ^ k) : ℕ) + (2 ^ k : ℕ)) / u * (B - A) =
        (2 * (q : ℝ) * (B - A)) / Q := by
      change (q : ℝ) * ((u / Q : ℕ) + Q) / u * (B - A) = _
      rw [hudiv]
      dsimp [u]
      push_cast
      field_simp
      ring
    calc
      |c - d| ≤ (q : ℝ) * ((u / (2 ^ k) : ℕ) + (2 ^ k : ℕ)) / u * (B - A) +
          2 * (q : ℝ) * u * (D / (L - u : ℕ)) := hfinite
      _ = (2 * (q : ℝ) * (B - A)) / Q +
          (2 * (q : ℝ) * D) * ((u : ℝ) / (L - u : ℕ)) := by rw [hfirst]; ring
      _ ≤ (2 * (q : ℝ) * (B - A)) / Q + (2 * (q : ℝ) * D) * (1 / Q) := by
        have hm := mul_le_mul_of_nonneg_left hratio
          (show 0 ≤ 2 * (q : ℝ) * D from by positivity)
        exact add_le_add le_rfl hm
      _ = K / (2 ^ k : ℕ) := by dsimp [K, Q]; ring
  have hz : Tendsto (fun k => K / (2 ^ k : ℕ)) atTop (nhds 0) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_div_atTop K
  have habs : |c - d| ≤ 0 := ge_of_tendsto hz (eventually_atTop.mpr ⟨1, hbound⟩)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm habs (abs_nonneg _)))

end Erdos197Density

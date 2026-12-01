import Erdos197Density.GridConstruction
import Erdos197Density.NearAP
import Erdos197Density.Width
import Erdos197Density.ExceptionalPredecessors

namespace Erdos197Density
namespace PhaseGrid

noncomputable def evolutionExponent (k : ℕ) : ℕ :=
  roundExponent ((Cursor.sequence (completedSplits k)).round + 1)

theorem evolution_dyadic (k : ℕ) : DyadicPhases (evolution.phases k) (evolutionExponent k) :=
  splitPhases_dyadic (completedSplits k)

theorem completedSplits_le (k : ℕ) : completedSplits k ≤ k := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range k)

theorem evolution_denominator_bound (k : ℕ) :
    2 ^ evolutionExponent k ≤ 2 ^ 48 * (2 * k + 1) ^ 11 := by
  have hden := splitPhases_denominator_bound (completedSplits k)
  rw [splitPhases_card] at hden
  have hcard : 2 * completedSplits k + 1 ≤ 2 * k + 1 := by
    have := completedSplits_le k
    omega
  exact hden.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard 11))

/-- Every fixed multiple of the local width fits the refined grid's separation scale. -/
theorem boundaryWidth_small_for_evolution (C : ℝ) (hC : 0 < C) (r : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ v : ℝ, (2 : ℝ) ^ k ≤ v →
      C * boundaryWidth v ≤ (separationScale (evolutionExponent (k + r)) : ℝ) * v := by
  let A : ℝ := 10000 * ((2 : ℝ) ^ 48) ^ 2
  let T : ℝ := C * A * (2 * (r : ℝ) + 3) ^ 22
  have hA : 0 < A := by dsimp [A]; positivity
  have hk_tendsto : Filter.Tendsto (fun k : ℕ => (k : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop
  have hlarge := ((Filter.tendsto_pow_atTop (by decide : 78 ≠ 0)).comp hk_tendsto).eventually_ge_atTop T
  filter_upwards [hlarge] with k hk
  intro v hv
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hlinear : 2 * ((k + r : ℕ) : ℝ) + 1 ≤
      (2 * (r : ℝ) + 3) * ((k : ℝ) + 1) := by
    push_cast
    nlinarith [mul_nonneg hk0 hr0]
  have hpow : (2 * ((k + r : ℕ) : ℝ) + 1) ^ 22 ≤
      ((2 * (r : ℝ) + 3) * ((k : ℝ) + 1)) ^ 22 :=
    pow_le_pow_left₀ (by positivity) hlinear 22
  have hbudget : C * A * (2 * ((k + r : ℕ) : ℝ) + 1) ^ 22 ≤ ((k : ℝ) + 1) ^ 100 := by
    calc
      _ ≤ C * A * (((2 * (r : ℝ) + 3) * ((k : ℝ) + 1)) ^ 22) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = T * ((k : ℝ) + 1) ^ 22 := by rw [mul_pow]; dsimp [T]; ring
      _ ≤ ((k : ℝ) + 1) ^ 78 * ((k : ℝ) + 1) ^ 22 :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      _ = ((k : ℝ) + 1) ^ 100 := by rw [← pow_add]
  have hratio : C / ((k : ℝ) + 1) ^ 100 ≤
      1 / (A * (2 * ((k + r : ℕ) : ℝ) + 1) ^ 22) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa only [one_mul, mul_assoc] using hbudget
  have hdenQ : (2 : ℚ) ^ evolutionExponent (k + r) ≤
      (2 : ℚ) ^ 48 * ((2 * (k + r) + 1 : ℕ) : ℚ) ^ 11 := by
    exact_mod_cast evolution_denominator_bound (k + r)
  have hsepQ := separationScale_lower_bound hdenQ
  have hsep : 1 / (A * (2 * ((k + r : ℕ) : ℝ) + 1) ^ 22) ≤
      (separationScale (evolutionExponent (k + r)) : ℝ) := by
    dsimp only [A]
    have hcast := (Rat.cast_le (K := ℝ)).mpr hsepQ
    push_cast at hcast
    simpa only [Nat.cast_add] using hcast
  have hPpos : (0 : ℝ) < 2 ^ k := by positivity
  have hvpos : 0 < v := hPpos.trans_le hv
  have hlog : (k : ℝ) ≤ Real.logb 2 v := by
    have h := (Real.logb_le_logb (b := 2) (by norm_num) hPpos hvpos).mpr hv
    simpa [Real.logb_pow] using h
  have hden : ((k : ℝ) + 1) ^ 100 ≤ (1 + Real.logb 2 v) ^ 100 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 100
  have hratio' : C / (1 + Real.logb 2 v) ^ 100 ≤ C / ((k : ℝ) + 1) ^ 100 :=
    div_le_div_of_nonneg_left hC.le (by positivity) hden
  calc
    C * boundaryWidth v = (C / (1 + Real.logb 2 v) ^ 100) * v := by
      unfold boundaryWidth
      ring
    _ ≤ (separationScale (evolutionExponent (k + r)) : ℝ) * v :=
      mul_le_mul_of_nonneg_right (hratio'.trans (hratio.trans hsep)) hvpos.le

theorem exists_boundary_width_threshold (C : ℝ) (hC : 0 < C) : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    ∀ a ∈ evolution.phases k,
      Real.exp (100 : ℝ) ≤ (PhaseEvolution.boundaryCenter k a : ℝ) ∧
      C * boundaryWidth (PhaseEvolution.boundaryCenter k a) ≤
        (separationScale (evolutionExponent k) : ℝ) * (PhaseEvolution.boundaryCenter k a : ℝ) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (boundaryWidth_small_for_evolution C hC 0)
  refine ⟨max N ⌈Real.exp (100 : ℝ)⌉₊, ?_⟩
  intro k hk a ha
  have hphase := evolution_phase_bounds k a ha
  have hcenterQ : (2 : ℚ) ^ k ≤ PhaseEvolution.boundaryCenter k a := by
    unfold PhaseEvolution.boundaryCenter
    nlinarith [show (0 : ℚ) < 2 ^ k by positivity]
  have hcenterR : (2 : ℝ) ^ k ≤ (PhaseEvolution.boundaryCenter k a : ℝ) := by
    exact_mod_cast hcenterQ
  have hkN : N ≤ k := (le_max_left _ _).trans hk
  have hkexp : ⌈Real.exp (100 : ℝ)⌉₊ ≤ k := (le_max_right _ _).trans hk
  have hpow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hceil : Real.exp (100 : ℝ) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hkexp)
  exact ⟨hceil.trans (hpow.trans hcenterR), by simpa using hN k hkN _ hcenterR⟩

theorem exists_boundary_geometry_threshold : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    ∀ a ∈ evolution.phases k,
      Real.exp (100 : ℝ) ≤ (PhaseEvolution.boundaryCenter k a : ℝ) ∧
      4 * boundaryWidth (PhaseEvolution.boundaryCenter k a) ≤
        (separationScale (evolutionExponent k) : ℝ) * (PhaseEvolution.boundaryCenter k a : ℝ) :=
  exists_boundary_width_threshold 4 (by norm_num)

theorem boundaryCenter_large_layer {N k : ℕ} {a : ℚ} (ha : a ∈ evolution.phases k)
    (hlarge : (2 : ℝ) ^ N ≤ (PhaseEvolution.boundaryCenter k a : ℝ)) : N ≤ k := by
  have hlargeQ : (2 : ℚ) ^ N ≤ PhaseEvolution.boundaryCenter k a := by exact_mod_cast hlarge
  exact phase_exponent_le_of_le (a := 1) (by norm_num) (evolution_phase_bounds k a ha).2
    (by simpa [PhaseEvolution.boundaryCenter, mul_comm] using hlargeQ)

theorem boundaryInterval_large_layer {N k n : ℕ} {a : ℚ}
    (hn : n ∈ evolution.boundaryInterval k a) (hlarge : 2 ^ (N + 2) ≤ n) : N ≤ k := by
  have hbound := (evolution.boundaryInterval_center_bounds evolution_phase_bounds hn).2
  have ha := evolution_phase_bounds k a hn.1.1
  have hcenter : (PhaseEvolution.boundaryCenter k a : ℝ) < (2 : ℝ) ^ (k + 1) := by
    have hq : PhaseEvolution.boundaryCenter k a < (2 : ℚ) ^ (k + 1) := by
      unfold PhaseEvolution.boundaryCenter
      rw [pow_succ]
      nlinarith [show (0 : ℚ) < 2 ^ k by positivity]
    exact_mod_cast hq
  have hnR : (n : ℝ) < (2 : ℝ) ^ (k + 2) := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
    linarith
  have hnN : n < 2 ^ (k + 2) := by exact_mod_cast hnR
  by_contra h
  have hkN : k + 2 ≤ N + 2 := by omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hkN
  omega

theorem boundary_centers_ordered {N : ℕ}
    (hN : ∀ k : ℕ, N ≤ k → ∀ a ∈ evolution.phases k,
      Real.exp (100 : ℝ) ≤ (PhaseEvolution.boundaryCenter k a : ℝ) ∧
      4 * boundaryWidth (PhaseEvolution.boundaryCenter k a) ≤
        (separationScale (evolutionExponent k) : ℝ) * (PhaseEvolution.boundaryCenter k a : ℝ))
    {k l n m : ℕ} {a c : ℚ} (hk : N ≤ k) (hl : N ≤ l)
    (hn : n ∈ evolution.boundaryInterval k a) (hm : m ∈ evolution.boundaryInterval l c)
    (hnm : n ≤ m) : PhaseEvolution.boundaryCenter k a ≤ PhaseEvolution.boundaryCenter l c := by
  have ha := hn.1.1
  have hc := hm.1.1
  have hUk := hN k hk a ha
  have hVl := hN l hl c hc
  by_contra h
  have hVU : PhaseEvolution.boundaryCenter l c < PhaseEvolution.boundaryCenter k a := lt_of_not_ge h
  have hlk : l ≤ k := phase_exponent_le (evolution_phase_bounds l c hc).1
    (evolution_phase_bounds k a ha).2 (by simpa [PhaseEvolution.boundaryCenter, mul_comm] using hVU)
  have hc' : c ∈ evolution.phases k := evolution_phases_monotone hlk hc
  have hVrays : PhaseEvolution.boundaryCenter l c ∈ rays (evolution.phases k) := by
    refine ⟨c, hc', (l : ℤ), ?_⟩
    simp [PhaseEvolution.boundaryCenter, mul_comm]
  have hUrays : PhaseEvolution.boundaryCenter k a ∈ rays (evolution.phases k) := by
    refine ⟨a, ha, (k : ℤ), ?_⟩
    simp [PhaseEvolution.boundaryCenter, mul_comm]
  have hVUR : (PhaseEvolution.boundaryCenter l c : ℝ) < PhaseEvolution.boundaryCenter k a := by
    exact_mod_cast hVU
  have hwidth := boundaryWidth_strictMonoOn.monotoneOn hVl.1 hUk.1 hVUR.le
  have hwpos : 0 ≤ boundaryWidth (PhaseEvolution.boundaryCenter k a) := by
    apply (boundaryWidth_pos _).le
    exact (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 100)).le.trans hUk.1
  have hnlo := (abs_le.mp hn.2).1
  have hmhi := (abs_le.mp hm.2).2
  have hnmR : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hnearR : |(PhaseEvolution.boundaryCenter l c : ℝ) + PhaseEvolution.boundaryCenter k a -
      2 * PhaseEvolution.boundaryCenter l c| ≤
      (separationScale (evolutionExponent k) : ℝ) * (PhaseEvolution.boundaryCenter k a : ℝ) := by
    rw [show (PhaseEvolution.boundaryCenter l c : ℝ) + PhaseEvolution.boundaryCenter k a -
        2 * PhaseEvolution.boundaryCenter l c =
        PhaseEvolution.boundaryCenter k a - PhaseEvolution.boundaryCenter l c by ring,
      abs_of_pos (sub_pos.mpr hVUR)]
    linarith
  have hnear : |PhaseEvolution.boundaryCenter l c + PhaseEvolution.boundaryCenter k a -
      2 * PhaseEvolution.boundaryCenter l c| ≤
      separationScale (evolutionExponent k) * PhaseEvolution.boundaryCenter k a := by
    exact_mod_cast hnearR
  have hsep := rays_near_ap (evolution_dyadic k) (evolution_phases_free k)
    hVrays hVrays hUrays le_rfl hVU.le hnear
  rcases hsep with ⟨_, heq⟩ | ⟨hdouble, hsmall⟩
  · exact (ne_of_lt hVU) heq
  · have hUpos : (0 : ℚ) < PhaseEvolution.boundaryCenter k a := by
      unfold PhaseEvolution.boundaryCenter
      exact mul_pos (by positivity) (lt_of_lt_of_le (by norm_num) (evolution_phase_bounds k a ha).1)
    linarith

/-- Far enough along the number line, boundary centres follow numerical point order. -/
theorem eventually_boundary_centers_ordered : ∃ X₀ : ℕ, ∀ n m : ℕ, X₀ ≤ n → n ≤ m →
    ∀ k l : ℕ, ∀ a c : ℚ, n ∈ evolution.boundaryInterval k a →
      m ∈ evolution.boundaryInterval l c →
        PhaseEvolution.boundaryCenter k a ≤ PhaseEvolution.boundaryCenter l c := by
  obtain ⟨N, hN⟩ := exists_boundary_geometry_threshold
  refine ⟨2 ^ (N + 2), ?_⟩
  intro n m hn hnm k l a c hna hmc
  exact boundary_centers_ordered hN (boundaryInterval_large_layer hna hn)
    (boundaryInterval_large_layer hmc (hn.trans hnm)) hna hmc hnm

theorem eventually_boundary_center_unique : ∃ X₀ : ℕ, ∀ n : ℕ, X₀ ≤ n →
    ∀ k l : ℕ, ∀ a c : ℚ, n ∈ evolution.boundaryInterval k a →
      n ∈ evolution.boundaryInterval l c →
        PhaseEvolution.boundaryCenter k a = PhaseEvolution.boundaryCenter l c := by
  obtain ⟨X₀, hX₀⟩ := eventually_boundary_centers_ordered
  refine ⟨X₀, ?_⟩
  intro n hn k l a c hna hnc
  exact le_antisymm (hX₀ n n hn le_rfl k l a c hna hnc)
    (hX₀ n n hn le_rfl l k c a hnc hna)

/-- Three boundary points in progression have equal centres or exact doubled upper centres. -/
theorem eventually_boundary_progression_centers : ∃ X₀ : ℕ, ∀ x y z : ℕ,
    X₀ ≤ x → x < y → x + z = 2 * y → ∀ i j k : ℕ, ∀ a c d : ℚ,
      x ∈ evolution.boundaryInterval i a → y ∈ evolution.boundaryInterval j c →
      z ∈ evolution.boundaryInterval k d →
        (PhaseEvolution.boundaryCenter i a = PhaseEvolution.boundaryCenter j c ∧
          PhaseEvolution.boundaryCenter j c = PhaseEvolution.boundaryCenter k d) ∨
        (PhaseEvolution.boundaryCenter k d = 2 * PhaseEvolution.boundaryCenter j c ∧
          PhaseEvolution.boundaryCenter i a < PhaseEvolution.boundaryCenter k d / 128) := by
  obtain ⟨N, hN⟩ := exists_boundary_geometry_threshold
  refine ⟨2 ^ (N + 2), ?_⟩
  intro x y z hx hxy hap i j k a c d hxa hyc hzd
  have hyz : y < z := by omega
  have hi := boundaryInterval_large_layer hxa hx
  have hj := boundaryInterval_large_layer hyc (hx.trans hxy.le)
  have hk := boundaryInterval_large_layer hzd (hx.trans (hxy.trans hyz).le)
  have hUV := boundary_centers_ordered hN hi hj hxa hyc hxy.le
  have hVW := boundary_centers_ordered hN hj hk hyc hzd hyz.le
  have hUW := hUV.trans hVW
  have ha := hxa.1.1
  have hc := hyc.1.1
  have hd := hzd.1.1
  have hik : i ≤ k := phase_exponent_le_of_le (evolution_phase_bounds i a ha).1
    (evolution_phase_bounds k d hd).2 (by simpa [PhaseEvolution.boundaryCenter, mul_comm] using hUW)
  have hjk : j ≤ k := phase_exponent_le_of_le (evolution_phase_bounds j c hc).1
    (evolution_phase_bounds k d hd).2 (by simpa [PhaseEvolution.boundaryCenter, mul_comm] using hVW)
  have ha' : a ∈ evolution.phases k := evolution_phases_monotone hik ha
  have hc' : c ∈ evolution.phases k := evolution_phases_monotone hjk hc
  have hUrays : PhaseEvolution.boundaryCenter i a ∈ rays (evolution.phases k) := by
    refine ⟨a, ha', (i : ℤ), ?_⟩
    simp [PhaseEvolution.boundaryCenter, mul_comm]
  have hVrays : PhaseEvolution.boundaryCenter j c ∈ rays (evolution.phases k) := by
    refine ⟨c, hc', (j : ℤ), ?_⟩
    simp [PhaseEvolution.boundaryCenter, mul_comm]
  have hWrays : PhaseEvolution.boundaryCenter k d ∈ rays (evolution.phases k) := by
    refine ⟨d, hd, (k : ℤ), ?_⟩
    simp [PhaseEvolution.boundaryCenter, mul_comm]
  have hU := hN i hi a ha
  have hV := hN j hj c hc
  have hW := hN k hk d hd
  have hUWR : (PhaseEvolution.boundaryCenter i a : ℝ) ≤ PhaseEvolution.boundaryCenter k d := by
    exact_mod_cast hUW
  have hVWR : (PhaseEvolution.boundaryCenter j c : ℝ) ≤ PhaseEvolution.boundaryCenter k d := by
    exact_mod_cast hVW
  have hwU := boundaryWidth_strictMonoOn.monotoneOn hU.1 hW.1 hUWR
  have hwV := boundaryWidth_strictMonoOn.monotoneOn hV.1 hW.1 hVWR
  have hapR : (x : ℝ) + z = 2 * y := by exact_mod_cast hap
  have hxbounds := abs_le.mp hxa.2
  have hybounds := abs_le.mp hyc.2
  have hzbounds := abs_le.mp hzd.2
  have hnearR : |(PhaseEvolution.boundaryCenter i a : ℝ) + PhaseEvolution.boundaryCenter k d -
      2 * PhaseEvolution.boundaryCenter j c| ≤
      (separationScale (evolutionExponent k) : ℝ) * (PhaseEvolution.boundaryCenter k d : ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith
  have hnear : |PhaseEvolution.boundaryCenter i a + PhaseEvolution.boundaryCenter k d -
      2 * PhaseEvolution.boundaryCenter j c| ≤
      separationScale (evolutionExponent k) * PhaseEvolution.boundaryCenter k d := by
    exact_mod_cast hnearR
  exact rays_near_ap (evolution_dyadic k) (evolution_phases_free k)
    hUrays hVrays hWrays hUV hVW hnear

/-- The neighbourhood needed by the height rule contains no second nominal boundary. -/
theorem eventually_no_other_boundary : ∃ D₀ : ℕ, ∀ k l : ℕ, ∀ a c : ℚ,
    a ∈ evolution.phases k → c ∈ evolution.phases l →
      (D₀ : ℝ) ≤ (PhaseEvolution.boundaryCenter k a : ℝ) →
      |(PhaseEvolution.boundaryCenter l c : ℝ) - PhaseEvolution.boundaryCenter k a| ≤
        9 * boundaryWidth (PhaseEvolution.boundaryCenter k a) →
      PhaseEvolution.boundaryCenter l c = PhaseEvolution.boundaryCenter k a := by
  obtain ⟨N, hN⟩ := exists_boundary_width_threshold 20 (by norm_num)
  have hclose : ∀ i j : ℕ, ∀ u v : ℚ, N ≤ j →
      u ∈ evolution.phases i → v ∈ evolution.phases j →
      PhaseEvolution.boundaryCenter i u ≤ PhaseEvolution.boundaryCenter j v →
      |(PhaseEvolution.boundaryCenter j v : ℝ) - PhaseEvolution.boundaryCenter i u| ≤
        20 * boundaryWidth (PhaseEvolution.boundaryCenter j v) →
      PhaseEvolution.boundaryCenter i u = PhaseEvolution.boundaryCenter j v := by
    intro i j u v hj hu hv huv hdist
    have hij := phase_exponent_le_of_le (evolution_phase_bounds i u hu).1
      (evolution_phase_bounds j v hv).2 (by simpa [PhaseEvolution.boundaryCenter, mul_comm] using huv)
    have hu' := evolution_phases_monotone hij hu
    have hUrays : PhaseEvolution.boundaryCenter i u ∈ rays (evolution.phases j) := by
      refine ⟨u, hu', (i : ℤ), ?_⟩
      simp [PhaseEvolution.boundaryCenter, mul_comm]
    have hVrays : PhaseEvolution.boundaryCenter j v ∈ rays (evolution.phases j) := by
      refine ⟨v, hv, (j : ℤ), ?_⟩
      simp [PhaseEvolution.boundaryCenter, mul_comm]
    have hbound := (hN j hj v hv).2
    have hnearR : |(PhaseEvolution.boundaryCenter j v : ℝ) - PhaseEvolution.boundaryCenter i u| ≤
        (separationScale (evolutionExponent j) : ℝ) * (PhaseEvolution.boundaryCenter j v : ℝ) :=
      hdist.trans hbound
    have hnear : |PhaseEvolution.boundaryCenter j v - PhaseEvolution.boundaryCenter i u| ≤
        separationScale (evolutionExponent j) * PhaseEvolution.boundaryCenter j v := by
      exact_mod_cast hnearR
    exact rays_near_eq (evolution_dyadic j) (evolution_phases_free j) hUrays hVrays huv hnear
  refine ⟨2 ^ N, ?_⟩
  intro k l a c ha hc hlarge hdist
  have hlarge' : (2 : ℝ) ^ N ≤ (PhaseEvolution.boundaryCenter k a : ℝ) := by
    exact_mod_cast hlarge
  have hk := boundaryCenter_large_layer ha hlarge'
  have hD := hN k hk a ha
  have hwD : 0 ≤ boundaryWidth (PhaseEvolution.boundaryCenter k a) :=
    (boundaryWidth_pos ((Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 100)).le.trans hD.1)).le
  rcases le_total (PhaseEvolution.boundaryCenter l c) (PhaseEvolution.boundaryCenter k a) with hQD | hDQ
  · apply hclose l k c a hk hc ha hQD
    rw [abs_sub_comm]
    exact hdist.trans (by linarith)
  · have hDQreal : (PhaseEvolution.boundaryCenter k a : ℝ) ≤ PhaseEvolution.boundaryCenter l c := by
      exact_mod_cast hDQ
    have hkl := phase_exponent_le_of_le (evolution_phase_bounds k a ha).1
      (evolution_phase_bounds l c hc).2 (by simpa [PhaseEvolution.boundaryCenter, mul_comm] using hDQ)
    have hl := hk.trans hkl
    have hwidth := boundaryWidth_strictMonoOn.monotoneOn hD.1 (hD.1.trans hDQreal) hDQreal
    apply Eq.symm
    apply hclose k l a c hl ha hc hDQ
    exact hdist.trans (by linarith)

theorem eventually_elementCenter_eq : ∃ X₀ : ℕ, ∀ n : ℕ, X₀ ≤ n →
    ∀ k : ℕ, ∀ a : ℚ, n ∈ evolution.boundaryInterval k a →
      evolution.elementCenter n = PhaseEvolution.boundaryCenter k a := by
  obtain ⟨X₀, hX₀⟩ := eventually_boundary_center_unique
  refine ⟨X₀, ?_⟩
  intro n hn k a hna
  have hcenter : ∃ j : ℕ, ∃ c : ℚ, n ∈ evolution.boundaryInterval j c ∧
      evolution.elementCenter n = PhaseEvolution.boundaryCenter j c := by
    apply Classical.epsilon_spec (p := fun center => ∃ j : ℕ, ∃ c : ℚ,
      n ∈ evolution.boundaryInterval j c ∧ center = PhaseEvolution.boundaryCenter j c)
    exact ⟨PhaseEvolution.boundaryCenter k a, k, a, hna, rfl⟩
  obtain ⟨j, c, hnc, hcenter⟩ := hcenter
  exact hcenter.trans (hX₀ n hn j k c a hnc hna)

end PhaseGrid
end Erdos197Density

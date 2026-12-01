import Erdos197Density.Basic

namespace Erdos197Density
namespace PhaseGrid

/-- Normalized ray progressions with the lower exponent bounded by `b`. -/
def APFreeUpTo (A : Finset ℚ) (b : ℕ) : Prop :=
  ∀ i ≤ b, ∀ j < 2, ∀ a ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a / (2 : ℚ) ^ i + d = 2 * c / (2 : ℚ) ^ j →
      a / (2 : ℚ) ^ i = c / (2 : ℚ) ^ j ∧ c / (2 : ℚ) ^ j = d

/-- The six nonconstant placements of a new phase in a normalized triple. -/
def forbiddenRoot (i j : ℕ) (a c : ℚ) : Fin 6 → ℚ
  | 0 => ((2 / (2 : ℚ) ^ j) * a - c) / (1 / (2 : ℚ) ^ i)
  | 1 => ((1 / (2 : ℚ) ^ i) * a + c) / (2 / (2 : ℚ) ^ j)
  | 2 => (2 / (2 : ℚ) ^ j) * c - (1 / (2 : ℚ) ^ i) * a
  | 3 => -a / (1 / (2 : ℚ) ^ i - 2 / (2 : ℚ) ^ j)
  | 4 => (2 / (2 : ℚ) ^ j) * a / (1 / (2 : ℚ) ^ i + 1)
  | 5 => -((1 / (2 : ℚ) ^ i) * a) / (1 - 2 / (2 : ℚ) ^ j)

def forbiddenCuts (A : Finset ℚ) (b : ℕ) : Finset ℚ :=
  (Finset.range (b + 1)).biUnion fun i =>
    (Finset.range 2).biUnion fun j =>
      (A ×ˢ A).biUnion fun ac =>
        Finset.univ.image (forbiddenRoot i j ac.1 ac.2)

theorem card_forbiddenCuts_le (A : Finset ℚ) (b : ℕ) :
    (forbiddenCuts A b).card ≤ 12 * (b + 1) * A.card ^ 2 := by
  calc
    (forbiddenCuts A b).card ≤
        ∑ i ∈ Finset.range (b + 1),
          ∑ j ∈ Finset.range 2, ∑ ac ∈ A ×ˢ A,
            (Finset.univ.image (forbiddenRoot i j ac.1 ac.2)).card := by
      apply Finset.card_biUnion_le.trans
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.card_biUnion_le.trans
      apply Finset.sum_le_sum
      intro j hj
      exact Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range (b + 1),
          ∑ j ∈ Finset.range 2, ∑ _ac ∈ A ×ˢ A, 6 := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro ac hac
      exact Finset.card_image_le.trans (by simp)
    _ = 12 * (b + 1) * A.card ^ 2 := by
      simp only [Finset.sum_const, Finset.card_range, Finset.card_product,
        smul_eq_mul]
      ring

theorem mem_forbiddenCuts {A : Finset ℚ} {b i j : ℕ} (hi : i ≤ b) (hj : j < 2)
    {a c : ℚ} (ha : a ∈ A) (hc : c ∈ A) (k : Fin 6) :
    forbiddenRoot i j a c k ∈ forbiddenCuts A b := by
  apply Finset.mem_biUnion.mpr
  refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
  apply Finset.mem_biUnion.mpr
  exact ⟨(a, c), Finset.mem_product.mpr ⟨ha, hc⟩,
    Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩

theorem all_new_trivial (i j : ℕ) (hj : j < 2) (t : ℚ) (ht : 0 < t)
    (h : t / (2 : ℚ) ^ i + t = 2 * t / (2 : ℚ) ^ j) :
    t / (2 : ℚ) ^ i = t / (2 : ℚ) ^ j ∧ t / (2 : ℚ) ^ j = t := by
  have hpow : (0 : ℚ) < 2 ^ i := by positivity
  have hdiv : 0 < t / (2 : ℚ) ^ i := div_pos ht hpow
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [pow_zero, div_one] at h ⊢
    constructor
    · linarith
    · trivial
  · norm_num at h
    linarith

/-- Avoiding the finitely many linear roots preserves normalized AP-freeness. -/
theorem insert_apFreeUpTo {A : Finset ℚ} {b : ℕ}
    (hpos : ∀ a ∈ A, (0 : ℚ) < a) (hA : APFreeUpTo A b)
    {t : ℚ} (ht : 0 < t) (hgood : t ∉ forbiddenCuts A b) :
    APFreeUpTo (insert t A) b := by
  intro i hi j hj a ha c hc d hd heq
  let p : ℚ := 1 / (2 : ℚ) ^ i
  let q : ℚ := 2 / (2 : ℚ) ^ j
  have hp : 0 < p := by dsimp [p]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have heq' : p * a + d = q * c := by
    dsimp [p, q]
    simpa only [one_div_mul_eq_div, div_mul_eq_mul_div, one_mul] using heq
  have hroot : ∀ a ∈ A, ∀ c ∈ A, ∀ k : Fin 6,
      t ≠ forbiddenRoot i j a c k := by
    intro a ha c hc k he
    exact hgood (he ▸ mem_forbiddenCuts hi hj ha hc k)
  rcases Finset.mem_insert.mp ha with ha | ha <;>
    rcases Finset.mem_insert.mp hc with hc | hc <;>
    rcases Finset.mem_insert.mp hd with hd | hd
  · subst a c d
    exact all_new_trivial i j hj t ht heq
  · subst a c
    exfalso
    apply hroot d hd d hd 3
    change t = -d / (p - q)
    have hne : p - q ≠ 0 := by
      have := hpos d hd
      intro hzero
      nlinarith
    apply (eq_div_iff hne).mpr
    nlinarith
  · subst a d
    exfalso
    apply hroot c hc c hc 4
    change t = q * c / (p + 1)
    apply (eq_div_iff (by linarith : p + 1 ≠ 0)).mpr
    nlinarith
  · subst a
    exfalso
    apply hroot c hc d hd 0
    change t = (q * c - d) / p
    apply (eq_div_iff (ne_of_gt hp)).mpr
    nlinarith
  · subst c d
    exfalso
    apply hroot a ha a ha 5
    change t = -(p * a) / (1 - q)
    have hne : 1 - q ≠ 0 := by
      have := hpos a ha
      intro hzero
      nlinarith
    apply (eq_div_iff hne).mpr
    nlinarith
  · subst c
    exfalso
    apply hroot a ha d hd 1
    change t = (p * a + d) / q
    apply (eq_div_iff (ne_of_gt hq)).mpr
    nlinarith
  · subst d
    exfalso
    apply hroot a ha c hc 2
    change t = q * c - p * a
    linarith
  · exact hA i hi j hj a ha c hc d hd heq

theorem exists_good_cut {A C : Finset ℚ} {b : ℕ}
    (hpos : ∀ a ∈ A, (0 : ℚ) < a) (hA : APFreeUpTo A b)
    (hCpos : ∀ t ∈ C, (0 : ℚ) < t)
    (hC : 12 * (b + 1) * A.card ^ 2 < C.card) :
    ∃ t ∈ C, APFreeUpTo (insert t A) b := by
  have hcard : (forbiddenCuts A b).card < C.card :=
    (card_forbiddenCuts_le A b).trans_lt hC
  obtain ⟨t, htC, htgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨t, htC, insert_apFreeUpTo hpos hA (hCpos t htC) htgood⟩

/-- Phases in the fundamental layer, on a common denominator `2^b`. -/
def DyadicPhases (A : Finset ℚ) (b : ℕ) : Prop :=
  ∀ a ∈ A, 1 ≤ a ∧ a < 2 ∧ ∃ n : ℤ, a * (2 : ℚ) ^ b = n

/-- All normalized dyadic ray progressions are constant. -/
def APFree (A : Finset ℚ) : Prop :=
  ∀ i j : ℕ, j < 2 → ∀ a ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a / (2 : ℚ) ^ i + d = 2 * c / (2 : ℚ) ^ j →
      a / (2 : ℚ) ^ i = c / (2 : ℚ) ^ j ∧ c / (2 : ℚ) ^ j = d

theorem normalized_exponent_le {a c d : ℚ} {b i j : ℕ}
    (ha0 : 0 < a) (ha2 : a < 2)
    (hc : ∃ n : ℤ, c * (2 : ℚ) ^ b = n)
    (hd : ∃ n : ℤ, d * (2 : ℚ) ^ b = n)
    (hj : j < 2) (heq : a / (2 : ℚ) ^ i + d = 2 * c / (2 : ℚ) ^ j) :
    i ≤ b := by
  obtain ⟨nc, hnc⟩ := hc
  obtain ⟨nd, hnd⟩ := hd
  have hD : (0 : ℚ) < 2 ^ b := by positivity
  have hp : (0 : ℚ) < 2 ^ i := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℤ, a / (2 : ℚ) ^ i * (2 : ℚ) ^ b = m := by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · refine ⟨2 * nc - nd, ?_⟩
      norm_num at heq ⊢
      calc
        a / 2 ^ i * 2 ^ b = (2 * c - d) * 2 ^ b := by congr 1; linarith
        _ = 2 * (nc : ℚ) - nd := by nlinarith
    · refine ⟨nc - nd, ?_⟩
      norm_num at heq ⊢
      calc
        a / 2 ^ i * 2 ^ b = (c - d) * 2 ^ b := by congr 1; linarith
        _ = (nc : ℚ) - nd := by nlinarith
  have hm0 : (0 : ℚ) < (m : ℚ) := by rw [← hm]; positivity
  have hm0' : (0 : ℤ) < m := by exact_mod_cast hm0
  have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ m)
  have hmul : (2 : ℚ) ^ i ≤ a * 2 ^ b := by
    have hdiv : (1 : ℚ) ≤ (a * 2 ^ b) / 2 ^ i := by
      calc
        (1 : ℚ) ≤ (m : ℚ) := hm1
        _ = (a * 2 ^ b) / 2 ^ i := by rw [← hm]; ring
    have := (le_div_iff₀ hp).mp hdiv
    simpa using this
  by_contra hi
  have hib : b + 1 ≤ i := by omega
  have hpow : (2 : ℚ) ^ (b + 1) ≤ 2 ^ i :=
    pow_le_pow_right₀ (by norm_num) hib
  rw [pow_succ] at hpow
  nlinarith

theorem apFree_of_upTo {A : Finset ℚ} {b : ℕ} (hph : DyadicPhases A b)
    (hA : APFreeUpTo A b) : APFree A := by
  intro i j hj a ha c hc d hd heq
  have hap := hph a ha
  have hi := normalized_exponent_le (by linarith : 0 < a) hap.2.1
    (hph c hc).2.2 (hph d hd).2.2 hj heq
  exact hA i hi j hj a ha c hc d hd heq

theorem apFree_iff_upTo {A : Finset ℚ} {b : ℕ} (hph : DyadicPhases A b) :
    APFree A ↔ APFreeUpTo A b := by
  constructor
  · intro hA i hi j hj a ha c hc d hd heq
    exact hA i j hj a ha c hc d hd heq
  · exact apFree_of_upTo hph

/-- A candidate on the common grid gives a fully AP-free enlarged phase set. -/
theorem exists_good_dyadic_cut {A C : Finset ℚ} {b : ℕ}
    (hAph : DyadicPhases A b) (hA : APFree A)
    (hCph : DyadicPhases C b)
    (hC : 12 * (b + 1) * A.card ^ 2 < C.card) :
    ∃ t ∈ C, APFree (insert t A) ∧ DyadicPhases (insert t A) b := by
  have hApos : ∀ a ∈ A, (0 : ℚ) < a := fun a ha => lt_of_lt_of_le (by norm_num) (hAph a ha).1
  have hCpos : ∀ t ∈ C, (0 : ℚ) < t := fun t ht => lt_of_lt_of_le (by norm_num) (hCph t ht).1
  obtain ⟨t, htC, ht⟩ := exists_good_cut hApos ((apFree_iff_upTo hAph).mp hA) hCpos hC
  have hph : DyadicPhases (insert t A) b := by
    intro a ha
    rcases Finset.mem_insert.mp ha with ha | ha
    · subst a
      exact hCph t htC
    · exact hAph a ha
  exact ⟨t, htC, apFree_of_upTo hph ht, hph⟩

/-- Denominator-`2^b` points in the closed search interval. -/
def candidates (b : ℕ) (l r : ℚ) : Finset ℚ :=
  (Finset.Icc ⌈l * (2 : ℚ) ^ b⌉ ⌊r * (2 : ℚ) ^ b⌋).image
    (fun n : ℤ => (n : ℚ) / (2 : ℚ) ^ b)

theorem card_candidates (b : ℕ) (l r : ℚ) :
    (candidates b l r).card = (⌊r * (2 : ℚ) ^ b⌋ + 1 - ⌈l * (2 : ℚ) ^ b⌉).toNat := by
  rw [candidates, Finset.card_image_of_injective, Int.card_Icc]
  intro x y h
  have hxy : (x : ℚ) = (y : ℚ) := (div_left_inj' (by positivity : (2 : ℚ) ^ b ≠ 0)).mp h
  exact_mod_cast hxy

theorem candidates_width_lt_card (b : ℕ) (l r : ℚ) :
    (2 : ℚ) ^ b * (r - l) - 1 < ((candidates b l r).card : ℚ) := by
  rw [card_candidates]
  have hl := Int.ceil_lt_add_one (l * (2 : ℚ) ^ b)
  have hr := Int.lt_floor_add_one (r * (2 : ℚ) ^ b)
  have hnat : (⌊r * (2 : ℚ) ^ b⌋ + 1 - ⌈l * (2 : ℚ) ^ b⌉ : ℤ) ≤
      ((⌊r * (2 : ℚ) ^ b⌋ + 1 - ⌈l * (2 : ℚ) ^ b⌉).toNat : ℤ) := Int.self_le_toNat _
  have hnat' : (⌊r * (2 : ℚ) ^ b⌋ : ℚ) + 1 - ⌈l * (2 : ℚ) ^ b⌉ ≤
      ((⌊r * (2 : ℚ) ^ b⌋ + 1 - ⌈l * (2 : ℚ) ^ b⌉).toNat : ℚ) := by
    exact_mod_cast hnat
  nlinarith

theorem mem_candidates_bounds {b : ℕ} {l r t : ℚ} (ht : t ∈ candidates b l r) :
    l ≤ t ∧ t ≤ r ∧ ∃ n : ℤ, t * (2 : ℚ) ^ b = n := by
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
  have hn' := Finset.mem_Icc.mp hn
  have hp : (0 : ℚ) < 2 ^ b := by positivity
  refine ⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_, n, ?_⟩
  · exact (Int.le_ceil _).trans (by exact_mod_cast hn'.1)
  · exact (by exact_mod_cast hn'.2 : (n : ℚ) ≤ ⌊r * (2 : ℚ) ^ b⌋).trans (Int.floor_le _)
  · exact div_mul_cancel₀ _ (ne_of_gt hp)

/-- One cut exists at the requested location once the search interval has enough grid points. -/
theorem exists_cut_in_interval {A : Finset ℚ} {b : ℕ} {l r : ℚ}
    (hAph : DyadicPhases A b) (hA : APFree A) (hl : 1 ≤ l) (hr : r < 2)
    (hwidth : (12 * (b + 1) * A.card ^ 2 : ℚ) ≤ (2 : ℚ) ^ b * (r - l) - 1) :
    ∃ t : ℚ, l ≤ t ∧ t ≤ r ∧ APFree (insert t A) ∧ DyadicPhases (insert t A) b := by
  have hCph : DyadicPhases (candidates b l r) b := by
    intro t ht
    obtain ⟨htl, htr, hn⟩ := mem_candidates_bounds ht
    exact ⟨hl.trans htl, htr.trans_lt hr, hn⟩
  have hcard : 12 * (b + 1) * A.card ^ 2 < (candidates b l r).card := by
    have h := hwidth.trans_lt (candidates_width_lt_card b l r)
    exact_mod_cast h
  obtain ⟨t, ht, hfree, hph⟩ := exists_good_dyadic_cut hAph hA hCph hcard
  have hb := mem_candidates_bounds ht
  exact ⟨t, hb.1, hb.2.1, hfree, hph⟩

theorem singleton_apFree (t : ℚ) (ht : 0 < t) : APFree {t} := by
  intro i j hj a ha c hc d hd heq
  simp only [Finset.mem_singleton] at ha hc hd
  subst a c d
  exact all_new_trivial i j hj t ht heq

theorem initial_phases : DyadicPhases {1} 0 ∧ APFree {1} := by
  refine ⟨?_, singleton_apFree 1 (by norm_num)⟩
  intro a ha
  simp only [Finset.mem_singleton] at ha
  subst a
  exact ⟨by norm_num, by norm_num, 1, by norm_num⟩

theorem dyadicPhases_mono {A : Finset ℚ} {b c : ℕ} (hA : DyadicPhases A b) (hbc : b ≤ c) :
    DyadicPhases A c := by
  intro a ha
  obtain ⟨ha1, ha2, n, hn⟩ := hA a ha
  refine ⟨ha1, ha2, n * (2 : ℤ) ^ (c - b), ?_⟩
  have hc : c = b + (c - b) := (Nat.add_sub_of_le hbc).symm
  rw [hc, pow_add, ← mul_assoc, hn]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  congr 2
  omega

theorem phase_exponent_le {a c : ℚ} {i k : ℕ} (ha : 1 ≤ a) (hc : c < 2)
    (h : a * (2 : ℚ) ^ i < c * (2 : ℚ) ^ k) : i ≤ k := by
  by_contra hik
  have hki : k + 1 ≤ i := by omega
  have hpow : (2 : ℚ) ^ (k + 1) ≤ 2 ^ i :=
    pow_le_pow_right₀ (by norm_num) hki
  have hp : (0 : ℚ) < 2 ^ k := by positivity
  have hpi : (0 : ℚ) < 2 ^ i := by positivity
  rw [pow_succ] at hpow
  nlinarith

theorem scale_phase {a : ℚ} {i k : ℕ} (hik : i ≤ k) :
    a * (2 : ℚ) ^ i / 2 ^ k = a / 2 ^ (k - i) := by
  have hp : (2 : ℚ) ^ k = 2 ^ i * 2 ^ (k - i) := by
    rw [← pow_add, Nat.add_sub_of_le hik]
  rw [hp]
  field_simp

/-- Normalized AP-freeness excludes progressions at arbitrary nonnegative ray heights. -/
theorem no_ap_nonnegative {A : Finset ℚ} (hA : APFree A)
    (hphase : ∀ a ∈ A, (1 : ℚ) ≤ a ∧ a < 2)
    {a c d : ℚ} (ha : a ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (i j k : ℕ) (hxy : a * (2 : ℚ) ^ i < c * (2 : ℚ) ^ j)
    (heq : a * (2 : ℚ) ^ i + d * (2 : ℚ) ^ k = 2 * (c * (2 : ℚ) ^ j)) : False := by
  have ha' := hphase a ha
  have hc' := hphase c hc
  have hd' := hphase d hd
  have hyz : c * (2 : ℚ) ^ j < d * (2 : ℚ) ^ k := by linarith
  have hik : i ≤ k := phase_exponent_le ha'.1 hd'.2 (hxy.trans hyz)
  have hjk : j ≤ k := phase_exponent_le hc'.1 hd'.2 hyz
  have hpk : (0 : ℚ) < 2 ^ k := by positivity
  have hpj : (0 : ℚ) < 2 ^ j := by positivity
  have hpai : 0 < a * (2 : ℚ) ^ i :=
    mul_pos (lt_of_lt_of_le (by norm_num) ha'.1) (by positivity)
  have hkj : k - j < 2 := by
    by_contra hkj
    have hle : j + 2 ≤ k := by omega
    have hpow : (2 : ℚ) ^ (j + 2) ≤ 2 ^ k :=
      pow_le_pow_right₀ (by norm_num) hle
    rw [pow_add] at hpow
    norm_num at hpow
    nlinarith
  have hnorm : a / (2 : ℚ) ^ (k - i) + d = 2 * (c / (2 : ℚ) ^ (k - j)) := by
    rw [← scale_phase hik, ← scale_phase hjk]
    field_simp
    nlinarith [heq]
  have hnorm' : a / (2 : ℚ) ^ (k - i) + d = 2 * c / (2 : ℚ) ^ (k - j) := by
    simpa only [mul_div_assoc] using hnorm
  have ht := (hA (k - i) (k - j) hkj a ha c hc d hd hnorm').1
  rw [← scale_phase hik, ← scale_phase hjk] at ht
  have hequal : a * (2 : ℚ) ^ i = c * (2 : ℚ) ^ j :=
    (div_left_inj' (ne_of_gt hpk)).mp ht
  exact (ne_of_lt hxy) hequal

/-- The union of all integral dyadic dilates of the phases. -/
def rays (A : Finset ℚ) : Set ℚ :=
  {x | ∃ a ∈ A, ∃ k : ℤ, x = a * (2 : ℚ) ^ k}

theorem shift_zpow (a : ℚ) (i n : ℤ) (hin : 0 ≤ i + n) :
    (a * (2 : ℚ) ^ i) * (2 : ℚ) ^ n = a * (2 : ℚ) ^ (i + n).toNat := by
  rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  have hpow : (2 : ℚ) ^ (i + n) = (2 : ℚ) ^ (i + n).toNat := by
    rw [← zpow_natCast]
    congr 1
    exact (Int.toNat_of_nonneg hin).symm
  rw [hpow]

/-- Every nonconstant progression in the full dyadic rays is excluded. -/
theorem rays_no_ap {A : Finset ℚ} (hA : APFree A)
    (hphase : ∀ a ∈ A, (1 : ℚ) ≤ a ∧ a < 2)
    {x y z : ℚ} (hx : x ∈ rays A) (hy : y ∈ rays A) (hz : z ∈ rays A)
    (hxy : x < y) (heq : x + z = 2 * y) : False := by
  obtain ⟨a, ha, i, rfl⟩ := hx
  obtain ⟨c, hc, j, rfl⟩ := hy
  obtain ⟨d, hd, k, rfl⟩ := hz
  let n := max (-i) (max (-j) (-k))
  have hi : 0 ≤ i + n := by dsimp [n]; omega
  have hj : 0 ≤ j + n := by dsimp [n]; omega
  have hk : 0 ≤ k + n := by dsimp [n]; omega
  have hpos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  have hxy' := mul_lt_mul_of_pos_right hxy hpos
  have heq' := congrArg (fun q : ℚ => q * (2 : ℚ) ^ n) heq
  rw [shift_zpow a i n hi, shift_zpow c j n hj] at hxy'
  simp only [add_mul, mul_assoc] at heq'
  have heq'' : a * (2 : ℚ) ^ (i + n).toNat + d * (2 : ℚ) ^ (k + n).toNat =
      2 * (c * (2 : ℚ) ^ (j + n).toNat) := by
    simpa only [← mul_assoc, shift_zpow a i n hi, shift_zpow c j n hj,
      shift_zpow d k n hk] using heq'
  exact no_ap_nonnegative hA hphase ha hc hd _ _ _ hxy' heq''

def roundExponent (r : ℕ) : ℕ := 16 * r + 32

def roundError (r : ℕ) : ℚ := 1 / (1024 * (3 : ℚ) ^ (2 * r))

theorem round_margin (r : ℕ) :
    (12 * (16 * r + 33) + 1) * 3 ^ (5 * r) < 2 ^ (16 * r + 22) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have hpoly : 12 * (16 * (r + 1) + 33) + 1 ≤ 2 * (12 * (16 * r + 33) + 1) := by
      omega
    have hthree : (3 : ℕ) ^ (5 * (r + 1)) = 243 * 3 ^ (5 * r) := by
      rw [show 5 * (r + 1) = 5 * r + 5 by omega, pow_add]
      norm_num
      ring
    have htwo : (2 : ℕ) ^ (16 * (r + 1) + 22) = 65536 * 2 ^ (16 * r + 22) := by
      rw [show 16 * (r + 1) + 22 = (16 * r + 22) + 16 by omega, pow_add]
      norm_num
      ring
    rw [hthree, htwo]
    calc
      (12 * (16 * (r + 1) + 33) + 1) * (243 * 3 ^ (5 * r)) ≤
          (2 * (12 * (16 * r + 33) + 1)) * (243 * 3 ^ (5 * r)) :=
        Nat.mul_le_mul_right _ hpoly
      _ = 486 * ((12 * (16 * r + 33) + 1) * 3 ^ (5 * r)) := by ring
      _ < 486 * 2 ^ (16 * r + 22) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ 65536 * 2 ^ (16 * r + 22) := Nat.mul_le_mul_right _ (by decide)

theorem round_search_room (r : ℕ) :
    (12 * (16 * r + 33) * 3 ^ (2 * r) + 1 : ℚ) <
      (2 : ℚ) ^ roundExponent r / (1024 * (3 : ℚ) ^ (3 * r)) := by
  have hmargin : ((12 * (16 * r + 33) + 1 : ℕ) : ℚ) * (3 : ℚ) ^ (5 * r) <
      (2 : ℚ) ^ (16 * r + 22) := by exact_mod_cast round_margin r
  push_cast at hmargin
  have hthree : (3 : ℚ) ^ (5 * r) = 3 ^ (2 * r) * 3 ^ (3 * r) := by
    rw [← pow_add]
    congr 1
    omega
  have hthreepos : (0 : ℚ) < 3 ^ (3 * r) := by positivity
  have hthreeone : (1 : ℚ) ≤ 3 ^ (2 * r) := one_le_pow₀ (by norm_num)
  have htwo : (2 : ℚ) ^ roundExponent r = 1024 * 2 ^ (16 * r + 22) := by
    dsimp [roundExponent]
    rw [show 16 * r + 32 = (16 * r + 22) + 10 by omega, pow_add]
    norm_num
    ring
  rw [htwo]
  apply (lt_div_iff₀ (by positivity : (0 : ℚ) < 1024 * 3 ^ (3 * r))).mpr
  rw [hthree] at hmargin
  nlinarith

theorem roundError_pos (r : ℕ) : 0 < roundError r := by
  dsimp [roundError]
  positivity

theorem roundError_le (r : ℕ) : roundError r ≤ 1 / 1024 := by
  dsimp [roundError]
  apply one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1024)
  have hpow : (1 : ℚ) ≤ 3 ^ (2 * r) := one_le_pow₀ (by norm_num)
  linarith

theorem round_width_budget (r m : ℕ) (hm : m ≤ 3 ^ r) {T : ℚ}
    (hT : 1 / (2 * (3 : ℚ) ^ r) ≤ T) :
    (12 * (roundExponent r + 1) * m ^ 2 : ℚ) ≤
      (2 : ℚ) ^ roundExponent r * (2 * roundError r * T) - 1 := by
  have hTmul : (1 : ℚ) ≤ T * (2 * 3 ^ r) :=
    (div_le_iff₀ (by positivity : (0 : ℚ) < 2 * 3 ^ r)).mp hT
  have hwidth : (2 : ℚ) ^ roundExponent r / (1024 * 3 ^ (3 * r)) ≤
      (2 : ℚ) ^ roundExponent r * (2 * roundError r * T) := by
    calc
      (2 : ℚ) ^ roundExponent r / (1024 * 3 ^ (3 * r)) ≤
          (2 : ℚ) ^ roundExponent r / (1024 * 3 ^ (3 * r)) * (T * (2 * 3 ^ r)) :=
        le_mul_of_one_le_right (by positivity) hTmul
      _ = (2 : ℚ) ^ roundExponent r * (2 * roundError r * T) := by
        dsimp [roundError]
        rw [show 3 * r = 2 * r + r by omega, pow_add]
        field_simp
  have hm' : (m : ℚ) ≤ (3 : ℚ) ^ r := by exact_mod_cast hm
  have hmsq : (m : ℚ) ^ 2 ≤ (3 : ℚ) ^ (2 * r) := by
    have h := sq_le_sq₀ (by positivity : (0 : ℚ) ≤ m) (by positivity : (0 : ℚ) ≤ 3 ^ r)
    have h' := h.mpr hm'
    simpa only [← pow_mul, Nat.mul_comm r 2] using h'
  have hcard : (12 * (roundExponent r + 1) * m ^ 2 : ℚ) ≤
      12 * (16 * r + 33) * (3 : ℚ) ^ (2 * r) := by
    dsimp [roundExponent]
    push_cast
    nlinarith
  have hroom := round_search_room r
  linarith

theorem exists_round_cut {A : Finset ℚ} (r : ℕ)
    (hAph : DyadicPhases A (roundExponent r)) (hA : APFree A)
    (hcard : A.card ≤ 3 ^ r) {T x : ℚ}
    (hT : 1 / (2 * (3 : ℚ) ^ r) ≤ T)
    (hl : 1 ≤ x - roundError r * T) (hr : x + roundError r * T < 2) :
    ∃ t : ℚ, |t - x| ≤ roundError r * T ∧
      APFree (insert t A) ∧ DyadicPhases (insert t A) (roundExponent r) := by
  have hwidth : (12 * (roundExponent r + 1) * A.card ^ 2 : ℚ) ≤
      (2 : ℚ) ^ roundExponent r *
        ((x + roundError r * T) - (x - roundError r * T)) - 1 := by
    convert round_width_budget r A.card hcard hT using 1
    ring
  obtain ⟨t, htl, htr, hfree, hph⟩ := exists_cut_in_interval hAph hA hl hr hwidth
  exact ⟨t, abs_le.mpr ⟨by linarith, by linarith⟩, hfree, hph⟩

/-- Both trisection cuts exist on the specified denominator, preserving the ray condition. -/
theorem exists_round_split {A : Finset ℚ} (r : ℕ)
    (hAph : DyadicPhases A (roundExponent r)) (hA : APFree A)
    (hcard : A.card + 1 ≤ 3 ^ r) {u v : ℚ}
    (hu : 1 ≤ u) (hv : v ≤ 2) (huv : u < v)
    (hT : 1 / (2 * (3 : ℚ) ^ r) ≤ v - u)
    (hleaf : ∀ a ∈ A, ¬ (u < a ∧ a < v)) :
    ∃ a c : ℚ, u < a ∧ a < c ∧ c < v ∧
      |a - (u + (v - u) / 3)| ≤ roundError r * (v - u) ∧
      |c - (v - (v - u) / 3)| ≤ roundError r * (v - u) ∧
      APFree (insert c (insert a A)) ∧
      DyadicPhases (insert c (insert a A)) (roundExponent r) ∧
      (insert c (insert a A)).card = A.card + 2 := by
  have he0 := roundError_pos r
  have he1 := roundError_le r
  have hfirstL : 1 ≤ u + (v - u) / 3 - roundError r * (v - u) := by nlinarith
  have hfirstR : u + (v - u) / 3 + roundError r * (v - u) < 2 := by nlinarith
  obtain ⟨a, ha, hAf, hAph'⟩ := exists_round_cut r hAph hA (by omega) hT hfirstL hfirstR
  have ha' := abs_le.mp ha
  have hua : u < a := by nlinarith
  have hav : a < v := by nlinarith
  have haA : a ∉ A := fun h => hleaf a h ⟨hua, hav⟩
  have hcard' : (insert a A).card ≤ 3 ^ r := by rw [Finset.card_insert_of_notMem haA]; omega
  have hsecondL : 1 ≤ v - (v - u) / 3 - roundError r * (v - u) := by nlinarith
  have hsecondR : v - (v - u) / 3 + roundError r * (v - u) < 2 := by nlinarith
  obtain ⟨c, hc, hCf, hCph⟩ := exists_round_cut r hAph' hAf hcard' hT hsecondL hsecondR
  have hc' := abs_le.mp hc
  have hac : a < c := by nlinarith
  have huc : u < c := hua.trans hac
  have hcv : c < v := by nlinarith
  have hcA : c ∉ insert a A := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact (ne_of_gt hac) h
    · exact hleaf c h ⟨huc, hcv⟩
  refine ⟨a, c, hua, hac, hcv, ha, hc, hCf, hCph, ?_⟩
  rw [Finset.card_insert_of_notMem hcA, Finset.card_insert_of_notMem haA]

theorem roundError_geometric (r : ℕ) :
    roundError r = (1 / 1024 : ℚ) * (1 / 9 : ℚ) ^ r := by
  dsimp [roundError]
  rw [pow_mul]
  norm_num
  rw [div_pow]
  field_simp
  simp

/-- A summable allowance for normalized leaf-length errors. -/
def lengthAllowance (r : ℕ) : ℚ := (1 / 128) * (1 - (1 / 9 : ℚ) ^ r)

theorem lengthAllowance_bounds (r : ℕ) :
    0 ≤ lengthAllowance r ∧ lengthAllowance r ≤ 1 / 128 := by
  have hp0 : (0 : ℚ) ≤ (1 / 9 : ℚ) ^ r := by positivity
  have hp1 : (1 / 9 : ℚ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  dsimp [lengthAllowance]
  constructor <;> linarith

theorem lengthAllowance_increment (r : ℕ) :
    12 * roundError (r + 1) ≤ lengthAllowance (r + 1) - lengthAllowance r := by
  rw [roundError_geometric]
  dsimp [lengthAllowance]
  rw [pow_succ]
  have hp : (0 : ℚ) ≤ (1 / 9 : ℚ) ^ r := by positivity
  nlinarith

theorem lengthAllowance_lower_step (r : ℕ) :
    1 - lengthAllowance (r + 1) ≤
      (1 - 6 * roundError (r + 1)) * (1 - lengthAllowance r) := by
  have hinc := lengthAllowance_increment r
  have he := roundError_pos (r + 1)
  have ha := (lengthAllowance_bounds r).1
  have hmul := mul_nonneg he.le ha
  nlinarith

theorem lengthAllowance_upper_step (r : ℕ) :
    (1 + 6 * roundError (r + 1)) * (1 + lengthAllowance r) ≤
      1 + lengthAllowance (r + 1) := by
  have hinc := lengthAllowance_increment r
  have he := roundError_pos (r + 1)
  have ha := (lengthAllowance_bounds r).2
  have hmul := mul_le_mul_of_nonneg_left ha he.le
  nlinarith

/-- One refinement preserves the normalized length bounds at the next depth. -/
theorem normalized_child_bounds (r : ℕ) {T L : ℚ}
    (hT : 1 - lengthAllowance r ≤ T * 3 ^ r ∧
      T * 3 ^ r ≤ 1 + lengthAllowance r)
    (hL : (1 / 3 - 2 * roundError (r + 1)) * T ≤ L ∧
      L ≤ (1 / 3 + 2 * roundError (r + 1)) * T) :
    1 - lengthAllowance (r + 1) ≤ L * 3 ^ (r + 1) ∧
      L * 3 ^ (r + 1) ≤ 1 + lengthAllowance (r + 1) := by
  have hp : (0 : ℚ) < 3 ^ r := by positivity
  have he := roundError_le (r + 1)
  have hlo := lengthAllowance_lower_step r
  have hhi := lengthAllowance_upper_step r
  have hf0 : (0 : ℚ) ≤ 1 - 6 * roundError (r + 1) := by linarith
  have hf1 : (0 : ℚ) ≤ 1 + 6 * roundError (r + 1) := by
    have := roundError_pos (r + 1)
    linarith
  have hTlo := mul_le_mul_of_nonneg_left hT.1 hf0
  have hThi := mul_le_mul_of_nonneg_left hT.2 hf1
  have hLlo := mul_le_mul_of_nonneg_right hL.1 hp.le
  have hLhi := mul_le_mul_of_nonneg_right hL.2 hp.le
  rw [pow_succ]
  constructor <;> nlinarith

theorem normalized_bounds_imply_length_bounds (r : ℕ) {T : ℚ}
    (hT : 1 - lengthAllowance r ≤ T * 3 ^ r ∧
      T * 3 ^ r ≤ 1 + lengthAllowance r) :
    1 / (2 * (3 : ℚ) ^ r) ≤ T ∧ T ≤ 2 / (3 : ℚ) ^ r := by
  have hp : (0 : ℚ) < 3 ^ r := by positivity
  have ha := lengthAllowance_bounds r
  constructor
  · apply (div_le_iff₀ (by positivity : (0 : ℚ) < 2 * 3 ^ r)).mpr
    nlinarith
  · apply (le_div_iff₀ hp).mpr
    linarith

end PhaseGrid
end Erdos197Density

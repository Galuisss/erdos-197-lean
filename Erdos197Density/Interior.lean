import Erdos197Density.Rank

/-! Finite reflection and parity structure of admissible orders. -/

namespace Erdos197Density

variable {S : Set ℕ} {rank : ℕ → ℕ}

/-- Successive comparisons on a progression have opposite directions. -/
theorem comparison_alternates (h : Admissible S rank) {x d : ℕ}
    (hd : 0 < d) (h₀ : x ∈ S) (h₁ : x + d ∈ S) (h₂ : x + 2 * d ∈ S) :
    (rank x < rank (x + d) ↔ ¬ rank (x + d) < rank (x + 2 * d)) := by
  have hm := h.mid x (x + d) (x + 2 * d) h₀ h₁ h₂ (by omega) (by omega)
  have hn : rank x ≠ rank (x + d) := fun he => by
    have := h.inj h₀ h₁ he
    omega
  omega

/-- Alternating edge directions depend only on the parity of the edge index. -/
theorem alternating_edge_parity (r : ℕ → ℕ) (b : ℕ)
    (halt : ∀ i, i + 2 ≤ b → (r i < r (i + 1) ↔ ¬ r (i + 1) < r (i + 2))) :
    ∀ i, i + 1 ≤ b → (r i < r (i + 1) ↔ r (i % 2) < r (i % 2 + 1)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hsmall : i < 2
    · simp [Nat.mod_eq_of_lt hsmall]
    · have hi₂ : 2 ≤ i := by omega
      have h₀ := halt (i - 2) (by omega)
      have h₁ := halt (i - 1) (by omega)
      have hprev := ih (i - 2) (by omega) (by omega)
      have e₀ : i - 2 + 1 = i - 1 := by omega
      have e₁ : i - 2 + 2 = i := by omega
      have e₂ : i - 1 + 1 = i := by omega
      have e₃ : i - 1 + 2 = i + 1 := by omega
      have e₄ : (i - 2) % 2 = i % 2 := by omega
      simp only [e₀, e₁, e₂, e₃, e₄] at h₀ h₁ hprev
      omega

/-- On an odd-length reflected row, every point is on the same side of the anchor.
The hypotheses use only comparisons, so this also applies to rows with omitted points
outside the reflected segment. -/
theorem odd_reflection_marks (r : ℕ → ℕ) (c b : ℕ) (hb : Odd b)
    (hne : ∀ i, i ≤ b → r i ≠ c)
    (hmirror : ∀ i, i ≤ b → (r i < c ↔ r (b - i) < c))
    (halt : ∀ i, i + 2 ≤ b → (r i < r (i + 1) ↔ ¬ r (i + 1) < r (i + 2))) :
    ∀ i, i ≤ b → (r i < c ↔ r 0 < c) := by
  have hbmod : b % 2 = 1 := Nat.odd_iff.mp hb
  have hedge : ∀ i, i < b → (r i < c ↔ r (i + 1) < c) := by
    intro i hi
    have hp := alternating_edge_parity r b halt i (by omega)
    have hq := alternating_edge_parity r b halt (b - i - 1) (by omega)
    have ep : (b - i - 1) % 2 = i % 2 := by omega
    have eq : b - i - 1 + 1 = b - i := by omega
    have em : b - (i + 1) = b - i - 1 := by omega
    simp only [ep, eq] at hq
    have hm₀ := hmirror i (by omega)
    have hm₁ := hmirror (i + 1) (by omega)
    rw [em] at hm₁
    have hn₀ := hne i (by omega)
    have hn₁ := hne (i + 1) (by omega)
    have hnm₀ := hne (b - i) (by omega)
    have hnm₁ := hne (b - i - 1) (by omega)
    omega
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (hedge i (by omega)).symm.trans (ih (by omega))

/-- Reflection about a present midpoint preserves comparison with that midpoint. -/
theorem midpoint_comparison (h : Admissible S rank) {x y z : ℕ}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (heq : x + z = 2 * y)
    (hne : x ≠ y) :
    (rank x < rank y ↔ rank z < rank y) := by
  have hn₁ : rank x ≠ rank y := fun he => hne (h.inj hx hy he)
  have hn₂ : rank z ≠ rank y := fun he => by
    have := h.inj hz hy he
    omega
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · have hm := h.mid x y z hx hy hz hxy heq
    omega
  · have hm := h.mid z y x hz hy hx (by omega) (by omega)
    omega

/-- An odd-offset reflected progression lies entirely before or entirely after
its centre anchor. -/
theorem odd_reflection_comparison (h : Admissible S rank) (a b d : ℕ)
    (hb : Odd b) (hd : 0 < d) (hp : a + b * d ∈ S)
    (hrow : ∀ i, i ≤ b → a + 2 * i * d ∈ S) :
    ∀ i, i ≤ b →
      (rank (a + 2 * i * d) < rank (a + b * d) ↔ rank a < rank (a + b * d)) := by
  have hbmod : b % 2 = 1 := Nat.odd_iff.mp hb
  have hne : ∀ i, i ≤ b → rank (a + 2 * i * d) ≠ rank (a + b * d) := by
    intro i hi he
    have heq := h.inj (hrow i hi) hp he
    have hbi : 2 * i = b := by nlinarith
    omega
  have hmirror : ∀ i, i ≤ b →
      (rank (a + 2 * i * d) < rank (a + b * d) ↔
        rank (a + 2 * (b - i) * d) < rank (a + b * d)) := by
    intro i hi
    apply midpoint_comparison h (hrow i hi) hp (hrow (b - i) (by omega))
    · have := Nat.sub_add_cancel hi
      nlinarith
    · intro he
      have hbi : 2 * i = b := by nlinarith
      omega
  have halt : ∀ i, i + 2 ≤ b →
      (rank (a + 2 * i * d) < rank (a + 2 * (i + 1) * d) ↔
        ¬ rank (a + 2 * (i + 1) * d) < rank (a + 2 * (i + 2) * d)) := by
    intro i hi
    have h₁ : a + 2 * i * d + 2 * d = a + 2 * (i + 1) * d := by ring
    have h₂ : a + 2 * i * d + 2 * (2 * d) = a + 2 * (i + 2) * d := by ring
    have ha := comparison_alternates h (x := a + 2 * i * d) (d := 2 * d)
      (by omega) (hrow i (by omega))
      (h₁.symm ▸ hrow (i + 1) (by omega))
      (h₂.symm ▸ hrow (i + 2) hi)
    simpa only [h₁, h₂] using ha
  simpa using odd_reflection_marks (fun i => rank (a + 2 * i * d))
    (rank (a + b * d)) b hb hne hmirror halt

/-- An odd-offset comparison agrees with the adjacent comparison if the reflected
segment is present. -/
theorem odd_offset_comparison (h : Admissible S rank) {M p q : ℕ}
    (hfull : Set.Icc 0 M ⊆ S) (hpq : p < q) (hqM : q ≤ M) (hqp : q ≤ 2 * p)
    (hodd : Odd (q - p)) :
    (rank p < rank q ↔ rank p < rank (p + 1)) := by
  let a := 2 * p - q
  let b := q - p
  have ha : a + b = p := by dsimp [a, b]; omega
  have hb : a + 2 * b = q := by dsimp [a, b]; omega
  have hrow : ∀ i, i ≤ b → a + 2 * i * 1 ∈ S := by
    intro i hi
    apply hfull
    simp only [Set.mem_Icc]
    constructor
    · omega
    · dsimp [a, b] at *
      omega
  have href := odd_reflection_comparison h a b 1 hodd (by omega)
    (by simpa [ha] using hfull (Set.mem_Icc.mpr ⟨by omega, by omega⟩ : p ∈ Set.Icc 0 M)) hrow
  have hbi : (b + 1) / 2 ≤ b := by
    have : 0 < b := by dsimp [b]; omega
    omega
  have hoddmod : b % 2 = 1 := Nat.odd_iff.mp hodd
  have h₀ := href b le_rfl
  have h₁ := href ((b + 1) / 2) hbi
  simp only [mul_one, ha] at h₀ h₁
  rw [hb] at h₀
  have he' : a + 2 * ((b + 1) / 2) = p + 1 := by omega
  rw [he'] at h₁
  have hpS : p ∈ S := hfull (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hqS : q ∈ S := hfull (Set.mem_Icc.mpr ⟨by omega, hqM⟩)
  have hp₁S : p + 1 ∈ S := hfull (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hn₀ : rank p ≠ rank q := fun heq => by
    have := h.inj hpS hqS heq
    omega
  have hn₁ : rank p ≠ rank (p + 1) := fun heq => by
    have := h.inj hpS hp₁S heq
    omega
  omega

/-- On a complete interval, edge comparisons are determined by index parity. -/
theorem interval_edge_parity (h : Admissible S rank) {M : ℕ}
    (hfull : Set.Icc 0 M ⊆ S) {i : ℕ} (hi : i + 1 ≤ M) :
    (rank i < rank (i + 1) ↔ rank (i % 2) < rank (i % 2 + 1)) := by
  apply alternating_edge_parity rank M _ i hi
  intro j hj
  have h₀ : j ∈ S := hfull (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
  have h₁ : j + 1 ∈ S := hfull (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
  have h₂ : j + 2 ∈ S := hfull (Set.mem_Icc.mpr ⟨by omega, hj⟩)
  simpa using comparison_alternates h (x := j) (d := 1) (by omega) h₀ h₁ h₂

/-- In the interior interval, every even position precedes every odd position,
or every odd position precedes every even position. -/
theorem interior_parity_comparison (h : Admissible S rank) {L x y : ℕ}
    (hL : 2 ≤ L) (hfull : Set.Icc 0 (3 * L) ⊆ S)
    (hx : x ∈ Set.Ico L (2 * L)) (hy : y ∈ Set.Ico L (2 * L))
    (hxeven : Even x) (hyodd : Odd y) :
    (rank x < rank y ↔ rank 0 < rank 1) := by
  have hxm : x % 2 = 0 := Nat.even_iff.mp hxeven
  have hym : y % 2 = 1 := Nat.odd_iff.mp hyodd
  simp only [Set.mem_Ico] at hx hy
  have hne : x ≠ y := by omega
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · have hodd : Odd (y - x) := Nat.odd_iff.mpr (by omega)
    have ho := odd_offset_comparison h hfull hxy (by omega) (by omega) hodd
    have he := interval_edge_parity h hfull (i := x) (by omega)
    simpa only [hxm, zero_add] using ho.trans he
  · have hodd : Odd (x - y) := Nat.odd_iff.mpr (by omega)
    have ho := odd_offset_comparison h hfull hyx (by omega) (by omega) hodd
    have he := interval_edge_parity h hfull (i := y) (by omega)
    simp only [hym] at he
    have ha := comparison_alternates h (x := 0) (d := 1) (by omega)
      (hfull (Set.mem_Icc.mpr ⟨by omega, by omega⟩))
      (hfull (Set.mem_Icc.mpr ⟨by omega, by omega⟩))
      (hfull (Set.mem_Icc.mpr ⟨by omega, by omega⟩))
    simp only [zero_add] at ha
    norm_num at ha he
    have hn : rank x ≠ rank y := fun heq => hne (h.inj
      (hfull (Set.mem_Icc.mpr ⟨by omega, by omega⟩))
      (hfull (Set.mem_Icc.mpr ⟨by omega, by omega⟩)) heq)
    omega

/-- The two parity classes in the interior occupy separate blocks of the order. -/
theorem interior_parity_blocks (h : Admissible S rank) {L : ℕ}
    (hL : 2 ≤ L) (hfull : Set.Icc 0 (3 * L) ⊆ S) :
    (∀ x ∈ Set.Ico L (2 * L), ∀ y ∈ Set.Ico L (2 * L),
      Even x → Odd y → rank x < rank y) ∨
    (∀ x ∈ Set.Ico L (2 * L), ∀ y ∈ Set.Ico L (2 * L),
      Even x → Odd y → rank y < rank x) := by
  by_cases horient : rank 0 < rank 1
  · exact Or.inl (fun x hx y hy he ho =>
      (interior_parity_comparison h hL hfull hx hy he ho).mpr horient)
  · right
    intro x hx y hy he ho
    have hcomp := interior_parity_comparison h hL hfull hx hy he ho
    have hne : rank x ≠ rank y := by
      intro heq
      have hxy := h.inj
        (hfull (Set.mem_Icc.mpr ⟨by omega, by have := hx.2; omega⟩))
        (hfull (Set.mem_Icc.mpr ⟨by omega, by have := hy.2; omega⟩)) heq
      have := Nat.even_iff.mp he
      have := Nat.odd_iff.mp ho
      omega
    omega

/-- An order prefix leaves one parity empty or fills one parity completely. -/
theorem interior_prefix_parity (h : Admissible S rank) {L : ℕ}
    (hL : 2 ≤ L) (hfull : Set.Icc 0 (3 * L) ⊆ S) (cut : ℕ) :
    (∀ x ∈ Set.Ico L (2 * L), Even x → rank x < cut) ∨
    (∀ x ∈ Set.Ico L (2 * L), Odd x → rank x < cut) ∨
    (∀ x ∈ Set.Ico L (2 * L), Even x → cut ≤ rank x) ∨
    (∀ x ∈ Set.Ico L (2 * L), Odd x → cut ≤ rank x) := by
  classical
  rcases interior_parity_blocks h hL hfull with heo | hoe
  · by_cases he : ∀ x ∈ Set.Ico L (2 * L), Even x → rank x < cut
    · exact Or.inl he
    · push Not at he
      obtain ⟨x, hx, he, hc⟩ := he
      exact Or.inr (Or.inr (Or.inr (fun y hy ho => by have := heo x hx y hy he ho; omega)))
  · by_cases ho : ∀ y ∈ Set.Ico L (2 * L), Odd y → rank y < cut
    · exact Or.inr (Or.inl ho)
    · push Not at ho
      obtain ⟨y, hy, ho, hc⟩ := ho
      exact Or.inr (Or.inr (Or.inl (fun x hx he => by have := hoe x hx y hy he ho; omega)))

/-- The parity-block assertion inside any fixed arithmetic residue class. -/
theorem interior_step_parity_comparison (h : Admissible S rank) {L r d u v : ℕ}
    (hfull : Set.Icc 0 (3 * L) ⊆ S)
    (hd : 0 < d) (hdL : d ≤ L) (hr : r < d)
    (hu : r + d * u ∈ Set.Ico L (2 * L))
    (hv : r + d * v ∈ Set.Ico L (2 * L)) (hue : Even u) (hvo : Odd v) :
    (rank (r + d * u) < rank (r + d * v) ↔ rank r < rank (r + d)) := by
  let ρ := fun i => rank (r + d * i)
  let M := max u v + 1
  have hρ : Admissible ((fun i => r + d * i) ⁻¹' S) ρ := h.affine r d hd
  have hM : r + d * M ≤ 3 * L := by
    dsimp [M]
    rcases le_total u v with huv | hvu
    · rw [max_eq_right huv]
      nlinarith [hv.2]
    · rw [max_eq_left hvu]
      nlinarith [hu.2]
  have hfull' : Set.Icc 0 M ⊆ ((fun i => r + d * i) ⁻¹' S) := by
    intro i hi
    apply hfull
    simp only [Set.mem_Icc]
    constructor
    · omega
    · have hmul := Nat.mul_le_mul_left d hi.2
      omega
  have huM : u + 1 ≤ M := by dsimp [M]; omega
  have hvM : v + 1 ≤ M := by dsimp [M]; omega
  have hum : u % 2 = 0 := Nat.even_iff.mp hue
  have hvm : v % 2 = 1 := Nat.odd_iff.mp hvo
  have huv : u ≠ v := by omega
  have hbalance : ∀ p q, r + d * p ∈ Set.Ico L (2 * L) →
      r + d * q ∈ Set.Ico L (2 * L) → q ≤ 2 * p := by
    intro p q hp hq
    by_contra hn
    have hqp : 2 * p + 1 ≤ q := by omega
    have hm := Nat.mul_le_mul_left d hqp
    nlinarith [hp.1, hq.2]
  rcases lt_or_gt_of_ne huv with huv | hvu
  · have ho := odd_offset_comparison hρ hfull' huv (by omega)
      (hbalance u v hu hv) (Nat.odd_iff.mpr (by omega))
    have he := interval_edge_parity hρ hfull' huM
    simpa only [hum, zero_add, ρ, mul_zero, add_zero, mul_one] using ho.trans he
  · have ho := odd_offset_comparison hρ hfull' hvu (by omega)
      (hbalance v u hv hu) (Nat.odd_iff.mpr (by omega))
    have he := interval_edge_parity hρ hfull' hvM
    simp only [hvm] at he
    have ha := comparison_alternates hρ (x := 0) (d := 1) (by omega)
      (hfull' (Set.mem_Icc.mpr ⟨by omega, by dsimp [M]; omega⟩))
      (hfull' (Set.mem_Icc.mpr ⟨by omega, by dsimp [M]; omega⟩))
      (hfull' (Set.mem_Icc.mpr ⟨by omega, by dsimp [M]; omega⟩))
    norm_num at ha he
    have hn : ρ u ≠ ρ v := fun heq => huv (hρ.inj
      (hfull' (Set.mem_Icc.mpr ⟨by omega, by omega⟩))
      (hfull' (Set.mem_Icc.mpr ⟨by omega, by omega⟩)) heq)
    have hresult : ρ u < ρ v ↔ ρ 0 < ρ 1 := by omega
    simpa only [ρ, mul_zero, mul_one, add_zero] using hresult

/-- Two sibling classes modulo `2d` have a uniform comparison in the interior. -/
theorem interior_sibling_comparison (h : Admissible S rank) {L r d x y : ℕ}
    (hfull : Set.Icc 0 (3 * L) ⊆ S) (hd : 0 < d) (hdL : d ≤ L) (hr : r < d)
    (hx : x ∈ Set.Ico L (2 * L)) (hy : y ∈ Set.Ico L (2 * L))
    (hxr : x % (2 * d) = r) (hyr : y % (2 * d) = r + d) :
    (rank x < rank y ↔ rank r < rank (r + d)) := by
  have hex : r + d * (2 * (x / (2 * d))) = x := by
    have he := Nat.mod_add_div x (2 * d)
    rw [hxr] at he
    nlinarith
  have hey : r + d * (2 * (y / (2 * d)) + 1) = y := by
    have he := Nat.mod_add_div y (2 * d)
    rw [hyr] at he
    nlinarith
  have hu : r + d * (2 * (x / (2 * d))) ∈ Set.Ico L (2 * L) := hex.symm ▸ hx
  have hv : r + d * (2 * (y / (2 * d)) + 1) ∈ Set.Ico L (2 * L) := hey.symm ▸ hy
  have he := interior_step_parity_comparison h hfull hd hdL hr hu hv
    (show Even (2 * (x / (2 * d))) from ⟨x / (2 * d), by omega⟩)
    (show Odd (2 * (y / (2 * d)) + 1) from ⟨y / (2 * d), by omega⟩)
  simpa only [hex, hey] using he

/-- Sibling residue classes occupy separate blocks. -/
theorem interior_sibling_blocks (h : Admissible S rank) {L r d : ℕ}
    (hfull : Set.Icc 0 (3 * L) ⊆ S) (hd : 0 < d) (hdL : d ≤ L) (hr : r < d) :
    (∀ x ∈ Set.Ico L (2 * L), ∀ y ∈ Set.Ico L (2 * L),
      x % (2 * d) = r → y % (2 * d) = r + d → rank x < rank y) ∨
    (∀ x ∈ Set.Ico L (2 * L), ∀ y ∈ Set.Ico L (2 * L),
      x % (2 * d) = r → y % (2 * d) = r + d → rank y < rank x) := by
  by_cases horient : rank r < rank (r + d)
  · exact Or.inl (fun x hx y hy hxr hyr =>
      (interior_sibling_comparison h hfull hd hdL hr hx hy hxr hyr).mpr horient)
  · right
    intro x hx y hy hxr hyr
    have hc := interior_sibling_comparison h hfull hd hdL hr hx hy hxr hyr
    have hn : rank x ≠ rank y := by
      intro heq
      have he := h.inj
        (hfull (Set.mem_Icc.mpr ⟨by omega, by have := hx.2; omega⟩))
        (hfull (Set.mem_Icc.mpr ⟨by omega, by have := hy.2; omega⟩)) heq
      subst y
      omega
    omega

/-- Every pair of distinct classes modulo a power of two occupies separate blocks. -/
theorem interior_dyadic_blocks (h : Admissible S rank) {L : ℕ}
    (hfull : Set.Icc 0 (3 * L) ⊆ S) :
    ∀ k, 2 ^ k ≤ L → ∀ r s, r < 2 ^ k → s < 2 ^ k → r ≠ s →
      (∀ x ∈ Set.Ico L (2 * L), ∀ y ∈ Set.Ico L (2 * L),
        x % (2 ^ k) = r → y % (2 ^ k) = s → rank x < rank y) ∨
      (∀ x ∈ Set.Ico L (2 * L), ∀ y ∈ Set.Ico L (2 * L),
        x % (2 ^ k) = r → y % (2 ^ k) = s → rank y < rank x) := by
  intro k
  induction k with
  | zero =>
    intro hk r s hr hs hne
    norm_num at hr hs
    omega
  | succ k ih =>
    intro hk r s hr hs hne
    let d := 2 ^ k
    have hd : 0 < d := Nat.pow_pos (by omega)
    have hpow : 2 ^ (k + 1) = 2 * d := by dsimp [d]; ring
    rw [hpow] at hk hr hs ⊢
    have hdL : d ≤ L := by omega
    by_cases hmod : r % d = s % d
    · have hpair : (r < d ∧ s = r + d) ∨ (s < d ∧ r = s + d) := by
        by_cases hrd : r < d
        · left
          have hrmod := Nat.mod_eq_of_lt hrd
          have hsd : d ≤ s := by
            by_contra hn
            have hsmod := Nat.mod_eq_of_lt (show s < d from by omega)
            omega
          have hsmod : s % d = s - d := by
            rw [Nat.mod_eq_sub_mod hsd, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hrmod : r % d = r - d := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hsd : s < d := by
            by_contra hn
            have hsmod : s % d = s - d := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          have hsmod := Nat.mod_eq_of_lt hsd
          right
          omega
      rcases hpair with ⟨hrd, rfl⟩ | ⟨hsd, rfl⟩
      · exact interior_sibling_blocks h hfull hd hdL hrd
      · rcases interior_sibling_blocks h hfull hd hdL hsd with hlt | hgt
        · exact Or.inr (fun x hx y hy hxr hyr => hlt y hy x hx hyr hxr)
        · exact Or.inl (fun x hx y hy hxr hyr => hgt y hy x hx hyr hxr)
    · have hreduce : ∀ x t, x % (2 * d) = t → x % d = t % d := by
        intro x t hxt
        have he := Nat.mod_mul_left_mod x 2 d
        rw [hxt] at he
        exact he.symm
      rcases ih hdL (r % d) (s % d) (Nat.mod_lt r hd) (Nat.mod_lt s hd) hmod with hlt | hgt
      · exact Or.inl (fun x hx y hy hxr hyr =>
          hlt x hx y hy (hreduce x r hxr) (hreduce y s hyr))
      · exact Or.inr (fun x hx y hy hxr hyr =>
          hgt x hx y hy (hreduce x r hxr) (hreduce y s hyr))

/-- At most one dyadic residue class is partially visited by an order prefix. -/
theorem interior_prefix_unique_partial (h : Admissible S rank) {L k r s cut : ℕ}
    (hfull : Set.Icc 0 (3 * L) ⊆ S) (hq : 2 ^ k ≤ L)
    (hr : r < 2 ^ k) (hs : s < 2 ^ k)
    (hrpartial : ∃ x ∈ Set.Ico L (2 * L), ∃ y ∈ Set.Ico L (2 * L),
      x % (2 ^ k) = r ∧ y % (2 ^ k) = r ∧ rank x < cut ∧ cut ≤ rank y)
    (hspartial : ∃ x ∈ Set.Ico L (2 * L), ∃ y ∈ Set.Ico L (2 * L),
      x % (2 ^ k) = s ∧ y % (2 ^ k) = s ∧ rank x < cut ∧ cut ≤ rank y) :
    r = s := by
  by_contra hne
  obtain ⟨x, hx, y, hy, hxr, hyr, hxc, hyc⟩ := hrpartial
  obtain ⟨x', hx', y', hy', hx's, hy's, hx'c, hy'c⟩ := hspartial
  rcases interior_dyadic_blocks h hfull k hq r s hr hs hne with hlt | hgt
  · have := hlt y hy x' hx' hyr hx's
    omega
  · have := hgt x hx y' hy' hxr hy's
    omega

/-- The right-reflected odd-offset comparison agrees with its last adjacent edge. -/
theorem right_odd_offset_comparison (h : Admissible S rank) {M p q : ℕ}
    (hfull : Set.Icc 0 M ⊆ S) (hpq : p < q) (href : 2 * q ≤ p + M)
    (hodd : Odd (q - p)) :
    (rank p < rank q ↔ rank (q - 1) < rank q) := by
  let b := q - p
  have hb : p + b = q := by dsimp [b]; omega
  have hbmod : b % 2 = 1 := Nat.odd_iff.mp hodd
  have hrow : ∀ i, i ≤ b → p + 2 * i * 1 ∈ S := by
    intro i hi
    apply hfull
    simp only [Set.mem_Icc]
    dsimp [b] at hi
    omega
  have hpS : p + b * 1 ∈ S := by
    apply hfull
    simp only [Set.mem_Icc, mul_one]
    omega
  have hr := odd_reflection_comparison h p b 1 hodd (by omega) hpS hrow
    ((b - 1) / 2) (by omega)
  have he : p + 2 * ((b - 1) / 2) = q - 1 := by omega
  simpa only [mul_one, hb, he] using hr.symm

/-- A reflected pair has the same direction as every edge of the same parity. -/
theorem reflected_pair_comparison (h : Admissible S rank) {M p q : ℕ}
    (hfull : Set.Icc 0 M ⊆ S) (hpq : p < q) (hqM : q ≤ M)
    (hodd : Odd (q - p)) (href : q ≤ 2 * p ∨ 2 * q ≤ p + M) :
    (rank p < rank q ↔ rank (p % 2) < rank (p % 2 + 1)) := by
  rcases href with hleft | hright
  · exact (odd_offset_comparison h hfull hpq hqM hleft hodd).trans
      (interval_edge_parity h hfull (by omega))
  · have ho := right_odd_offset_comparison h hfull hpq hright hodd
    have he := interval_edge_parity h hfull (i := q - 1) (by omega)
    have hmod : (q - 1) % 2 = p % 2 := by
      have := Nat.odd_iff.mp hodd
      omega
    have hq : q - 1 + 1 = q := by omega
    rw [hq, hmod] at he
    exact ho.trans he

/-- Opposite-parity reflected pairs obey a single parity orientation throughout a row. -/
theorem reflected_pair_orientation (h : Admissible S rank) {M p q : ℕ}
    (hfull : Set.Icc 0 M ⊆ S) (hpq : p < q) (hqM : q ≤ M)
    (hodd : Odd (q - p)) (href : q ≤ 2 * p ∨ 2 * q ≤ p + M) :
    (Even p → (rank p < rank q ↔ rank 0 < rank 1)) ∧
    (Odd p → (rank q < rank p ↔ rank 0 < rank 1)) := by
  have hc := reflected_pair_comparison h hfull hpq hqM hodd href
  constructor
  · intro hp
    simpa only [Nat.even_iff.mp hp, zero_add] using hc
  · intro hp
    simp only [Nat.odd_iff.mp hp] at hc
    have hM : 2 ≤ M := by
      rcases href with hl | hr
      · have := Nat.odd_iff.mp hodd
        omega
      · omega
    have ha := comparison_alternates h (x := 0) (d := 1) (by omega)
      (hfull (Set.mem_Icc.mpr ⟨by omega, by omega⟩))
      (hfull (Set.mem_Icc.mpr ⟨by omega, by omega⟩))
      (hfull (Set.mem_Icc.mpr ⟨by omega, hM⟩))
    norm_num at ha hc
    have hn : rank p ≠ rank q := by
      intro heq
      have := h.inj
        (hfull (Set.mem_Icc.mpr ⟨by omega, by omega⟩))
        (hfull (Set.mem_Icc.mpr ⟨by omega, hqM⟩)) heq
      omega
    omega

end Erdos197Density

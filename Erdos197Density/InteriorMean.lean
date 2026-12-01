import Erdos197Density.Interior

/-! Counts of admissible order prefixes on equal-length interior intervals. -/

namespace Erdos197Density

private theorem count_periodic_multiple (P : ℕ → Prop) [DecidablePred P] (q : ℕ)
    (hp : Function.Periodic P q) :
    ∀ m, Nat.count P (m * q) = m * Nat.count P q := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Nat.count_add, ih]
    have he : (fun x => P (m * q + x)) = P := by
      funext x
      exact propext (by simpa [Nat.nsmul_eq_mul, add_comm] using congrArg id (hp.nsmul m x))
    simp only [he]
    ring

private theorem periodic_interval_bounds (P : ℕ → Prop) [DecidablePred P]
    {q : ℕ} (hq : 0 < q) (hp : Function.Periodic P q) (a u : ℕ) :
    (u / q) * Nat.count P q ≤ ((Finset.Ico a (a + u)).filter P).card ∧
    ((Finset.Ico a (a + u)).filter P).card ≤ (u / q + 1) * Nat.count P q := by
  have hm := Nat.mod_add_div u q
  have hr := Nat.mod_lt u hq
  have hcount : ∀ m, ((Finset.Ico a (a + m * q)).filter P).card =
      m * Nat.count P q := by
    intro m
    rw [Nat.filter_Ico_card_eq_of_periodic a (m * q) P (by
      simpa [Nat.nsmul_eq_mul] using hp.nsmul m), count_periodic_multiple P q hp]
  constructor
  · rw [← hcount]
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    apply Finset.Ico_subset_Ico le_rfl
    exact Nat.add_le_add_left (Nat.div_mul_le_self u q) a
  · rw [← hcount]
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    apply Finset.Ico_subset_Ico le_rfl
    nlinarith

/-- Periodic lower and upper indicators differing in at most one residue give
a uniform count comparison between equal-length intervals. -/
theorem periodic_sandwich_count (P F G : ℕ → Prop)
    [DecidablePred P] [DecidablePred F] [DecidablePred G]
    {q a b u : ℕ} (hq : 0 < q) (hf : Function.Periodic F q)
    (hg : Function.Periodic G q) (hcounts : Nat.count G q ≤ Nat.count F q + 1)
    (hupper : ∀ x ∈ Finset.Ico a (a + u), P x → G x)
    (hlower : ∀ x ∈ Finset.Ico b (b + u), F x → P x) :
    ((Finset.Ico a (a + u)).filter P).card ≤
      ((Finset.Ico b (b + u)).filter P).card + u / q + q := by
  have hu := (periodic_interval_bounds G hq hg a u).2
  have hl := (periodic_interval_bounds F hq hf b u).1
  have huc : ((Finset.Ico a (a + u)).filter P).card ≤
      ((Finset.Ico a (a + u)).filter G).card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
      hupper x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2⟩
  have hlc : ((Finset.Ico b (b + u)).filter F).card ≤
      ((Finset.Ico b (b + u)).filter P).card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
      hlower x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2⟩
  have hgq : Nat.count G q ≤ q := Nat.count_le G
  have hmul := Nat.mul_le_mul_left (u / q) hcounts
  nlinarith

/-- Counts on equal-length interior intervals differ by at most `u/q + q`,
for every dyadic modulus `q` no larger than the interior length. -/
theorem interior_prefix_count_difference {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) {L k a b u cut : ℕ}
    (hfull : Set.Icc 0 (3 * L) ⊆ S) (hq : 2 ^ k ≤ L)
    (ha : Set.Ico a (a + u) ⊆ Set.Ico L (2 * L))
    (hb : Set.Ico b (b + u) ⊆ Set.Ico L (2 * L)) :
    ((Finset.Ico a (a + u)).filter (fun x => rank x < cut)).card ≤
      ((Finset.Ico b (b + u)).filter (fun x => rank x < cut)).card +
        u / (2 ^ k) + 2 ^ k := by
  classical
  let q := 2 ^ k
  let F := fun n => ∀ x ∈ Set.Ico L (2 * L), x % q = n % q → rank x < cut
  let G := fun n => ∃ x ∈ Set.Ico L (2 * L), x % q = n % q ∧ rank x < cut
  have hf : Function.Periodic F q := by
    intro n
    simp [F]
  have hg : Function.Periodic G q := by
    intro n
    simp [G]
  have hpartial : ∀ n, n < q → G n → ¬ F n →
      ∃ x ∈ Set.Ico L (2 * L), ∃ y ∈ Set.Ico L (2 * L),
        x % q = n ∧ y % q = n ∧ rank x < cut ∧ cut ≤ rank y := by
    intro n hn hgn hfn
    obtain ⟨x, hx, hxn, hxc⟩ := hgn
    dsimp [F] at hfn
    push Not at hfn
    obtain ⟨y, hy, hyn, hyc⟩ := hfn
    exact ⟨x, hx, y, hy, by simpa [Nat.mod_eq_of_lt hn] using hxn,
      by simpa [Nat.mod_eq_of_lt hn] using hyn, hxc, hyc⟩
  have hcard : ((Finset.range q).filter (fun n => G n ∧ ¬ F n)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro r hr s hs
    obtain ⟨hr, hgr, hfr⟩ := Finset.mem_filter.mp hr
    obtain ⟨hs, hgs, hfs⟩ := Finset.mem_filter.mp hs
    exact interior_prefix_unique_partial h hfull hq
      (Finset.mem_range.mp hr) (Finset.mem_range.mp hs)
      (hpartial r (Finset.mem_range.mp hr) hgr hfr)
      (hpartial s (Finset.mem_range.mp hs) hgs hfs)
  have hcounts : Nat.count G q ≤ Nat.count F q + 1 := by
    have hsub : (Finset.range q).filter G ⊆
        (Finset.range q).filter F ∪ (Finset.range q).filter (fun n => G n ∧ ¬ F n) := by
      intro n hn
      obtain ⟨hn, hgn⟩ := Finset.mem_filter.mp hn
      by_cases hfn : F n
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hfn⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hgn, hfn⟩)
    calc
      Nat.count G q = ((Finset.range q).filter G).card :=
        Nat.count_eq_card_filter_range G q
      _ ≤ ((Finset.range q).filter F ∪
          (Finset.range q).filter (fun n => G n ∧ ¬ F n)).card := Finset.card_le_card hsub
      _ ≤ ((Finset.range q).filter F).card +
          ((Finset.range q).filter (fun n => G n ∧ ¬ F n)).card := Finset.card_union_le _ _
      _ ≤ ((Finset.range q).filter F).card + 1 := Nat.add_le_add_left hcard _
      _ = Nat.count F q + 1 := congrArg (· + 1) (Nat.count_eq_card_filter_range F q).symm
  apply periodic_sandwich_count (fun x => rank x < cut) F G
    (Nat.pow_pos (by omega)) hf hg hcounts
  · intro x hx hxc
    exact ⟨x, ha (by simpa using hx), rfl, hxc⟩
  · intro x hx hfx
    exact hfx x (hb (by simpa using hx)) rfl

/-- The two prefix means differ by at most `1/q + q/u`. -/
theorem interior_prefix_mean_difference {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) {L k a b u cut : ℕ}
    (hfull : Set.Icc 0 (3 * L) ⊆ S) (hq : 2 ^ k ≤ L) (hu : 0 < u)
    (ha : Set.Ico a (a + u) ⊆ Set.Ico L (2 * L))
    (hb : Set.Ico b (b + u) ⊆ Set.Ico L (2 * L)) :
    |(((Finset.Ico a (a + u)).filter (fun x => rank x < cut)).card : ℝ) / u -
      (((Finset.Ico b (b + u)).filter (fun x => rank x < cut)).card : ℝ) / u| ≤
        1 / (2 ^ k : ℕ) + (2 ^ k : ℕ) / (u : ℝ) := by
  classical
  let A := ((Finset.Ico a (a + u)).filter (fun x => rank x < cut)).card
  let B := ((Finset.Ico b (b + u)).filter (fun x => rank x < cut)).card
  let q := 2 ^ k
  have hAB : A ≤ B + u / q + q := interior_prefix_count_difference h hfull hq ha hb
  have hBA : B ≤ A + u / q + q := interior_prefix_count_difference h hfull hq hb ha
  have hABR : (A : ℝ) ≤ (B : ℝ) + (u / q : ℕ) + q := by exact_mod_cast hAB
  have hBAR : (B : ℝ) ≤ (A : ℝ) + (u / q : ℕ) + q := by exact_mod_cast hBA
  have habs : |(A : ℝ) - B| ≤ (u / q : ℕ) + q := abs_le.mpr ⟨by linarith, by linarith⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast (Nat.pow_pos (by omega) : 0 < q)
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hm : ((u / q : ℕ) : ℝ) ≤ (u : ℝ) / q := by
    apply (le_div_iff₀ hqR).mpr
    exact_mod_cast Nat.div_mul_le_self u q
  change |(A : ℝ) / u - (B : ℝ) / u| ≤ 1 / (q : ℝ) + (q : ℝ) / u
  rw [← sub_div, abs_div, abs_of_pos huR]
  apply (div_le_iff₀ huR).mpr
  calc
    |(A : ℝ) - B| ≤ (u / q : ℕ) + q := habs
    _ ≤ (u : ℝ) / q + q := by linarith
    _ = (1 / (q : ℝ) + (q : ℝ) / u) * u := by
      field_simp

end Erdos197Density

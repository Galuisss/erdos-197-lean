import Erdos197Density.ExtremalResidues

namespace Erdos197Density

open Filter
open scoped Topology
noncomputable section
open Classical

/-- One fixed anchor in each nonempty class precedes every sufficiently late point. -/
theorem Permutable.eventually_old_residue_anchors {S : Set ℕ} (hS : Permutable S)
    (modulus : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ rank : ℕ → ℕ, Admissible S rank ∧
      ∀ᶠ N : ℕ in atTop, ∀ r : Fin modulus,
        (∃ a ∈ S, a % modulus = r.val) →
        ∃ a ∈ S, a % modulus = r.val ∧ (a : ℝ) < ε * N ∧ a < N ∧
          ∀ y, N ≤ y → y ∈ S → rank a < rank y := by
  obtain ⟨hpos, rank, hrank⟩ := hS
  have hex : ∀ r : Fin modulus, ∃ a : ℕ,
      (∃ b ∈ S, b % modulus = r.val) → a ∈ S ∧ a % modulus = r.val := by
    intro r
    by_cases hr : ∃ a ∈ S, a % modulus = r.val
    · obtain ⟨a, ha, hamod⟩ := hr
      exact ⟨a, fun _ => ⟨ha, hamod⟩⟩
    · exact ⟨0, fun hh => False.elim (hr hh)⟩
  choose a ha using hex
  let maxRank := Finset.univ.sup (fun r : Fin modulus => rank (a r))
  let maxAnchor := Finset.univ.sup a
  obtain ⟨B, hB⟩ := (hrank.rankPrefix_finite (maxRank + 1)).bddAbove
  have hlarge : ∀ᶠ N : ℕ in atTop, (maxAnchor : ℝ) < ε * N :=
    (Tendsto.const_mul_atTop hε tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  refine ⟨rank, hrank, ?_⟩
  filter_upwards [hlarge, eventually_ge_atTop (B + 1), eventually_ge_atTop (maxAnchor + 1)]
    with N hNε hNB hNA
  intro r hr
  have harank : rank (a r) ≤ maxRank := Finset.le_sup (f := fun r : Fin modulus => rank (a r)) (Finset.mem_univ r)
  have haval : a r ≤ maxAnchor := Finset.le_sup (f := a) (Finset.mem_univ r)
  refine ⟨a r, (ha r hr).1, (ha r hr).2, ?_, by omega, ?_⟩
  · exact (by exact_mod_cast haval : (a r : ℝ) ≤ maxAnchor).trans_lt hNε
  · intro y hyN hyS
    by_contra h
    have hyRank : rank y < maxRank + 1 := by omega
    have hyB := hB (show y ∈ rankPrefix S rank (maxRank + 1) from ⟨hyS, hyRank⟩)
    omega

theorem exists_residue_mem_of_intervalResidueCount_pos {S : Set ℕ} {a b q r : ℕ}
    (hr : r < q) (hcount : 0 < intervalResidueCount S a b q r) :
    ∃ n ∈ S, n % q = r := by
  unfold intervalResidueCount intervalCount at hcount
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hcount
  simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hn
  exact ⟨n, hn.2.1, by simpa only [Nat.mod_eq_of_lt hr] using hn.2.2⟩

theorem exists_residue_mem_of_residueCount_pos {S : Set ℕ} {X q r : ℕ}
    (hr : r < q) (hcount : 0 < residueCount S X q r) :
    ∃ n ∈ S, n % q = r :=
  exists_residue_mem_of_intervalResidueCount_pos hr hcount

/-- Positive common class limits ensure every anchor class exists along the sequence. -/
theorem eventually_residue_classes_nonempty_of_window_limits
    {S : ℕ → Set ℕ} {N : ℕ → ℕ} {C q : ℕ} {v : ℝ}
    (hv : 0 < v)
    (hlim : ∀ r : Fin q, Tendsto (fun i => windowResidueDensityRatio (S i) C (N i) q r)
      atTop (nhds v)) :
    ∀ᶠ i in atTop, ∀ r : Fin q, ∃ a ∈ S i, a % q = r.val := by
  apply eventually_all.mpr
  intro r
  have hpositive := (tendsto_order.mp (hlim r)).1 0 hv
  filter_upwards [hpositive] with i hi
  apply exists_residue_mem_of_intervalResidueCount_pos (a := N i)
    (b := ⌊(C : ℝ) * N i⌋₊) r.isLt
  by_contra h
  have hz : intervalResidueCount (S i) (N i) ⌊(C : ℝ) * N i⌋₊ q r = 0 := by omega
  simp [windowResidueDensityRatio, hz] at hi

/-- Near-extremal windows admit old anchors in every class of any fixed fine modulus. -/
theorem exists_anchored_extremal_windows (C modulus : ℕ) (hC : 2 ≤ C) (hm : 0 < modulus)
    (hvalue : 0 < sigma C) (P : ℕ → Set ℕ → ℕ → Prop)
    (hP : ∀ i S, Permutable S → ∀ᶠ N in atTop, P i S N) :
    ∃ (S : ℕ → Set ℕ) (N : ℕ → ℕ) (rank : ℕ → ℕ → ℕ) (anchor : ℕ → Fin modulus → ℕ),
      (∀ i, Permutable (S i)) ∧ (∀ i, Admissible (S i) (rank i)) ∧
      (∀ i, i ≤ N i) ∧ (∀ i, P i (S i) (N i)) ∧ Tendsto N atTop atTop ∧
      Tendsto (fun i => windowDensityRatio (S i) C (N i)) atTop (nhds (sigma C)) ∧
      (∀ r : Fin modulus, Tendsto (fun i => windowResidueDensityRatio (S i) C (N i) modulus r)
        atTop (nhds (sigma C))) ∧
      (∀ r : Fin modulus, Tendsto (fun i => (anchor i r : ℝ) / N i) atTop (nhds 0)) ∧
      ∀ᶠ i in atTop, ∀ r : Fin modulus,
        anchor i r ∈ S i ∧ anchor i r % modulus = r.val ∧ anchor i r < N i ∧
          ∀ y, N i ≤ y → y ∈ S i → rank i (anchor i r) < rank i y := by
  let e := fun i : ℕ => (1 : ℝ) / (i + 1)
  have he : ∀ i, 0 < e i := by intro i; dsimp [e]; positivity
  let Q := fun i (S : Set ℕ) N => P i S N ∧ ∃ rank : ℕ → ℕ, Admissible S rank ∧
    ∀ r : Fin modulus, (∃ a ∈ S, a % modulus = r.val) →
      ∃ a ∈ S, a % modulus = r.val ∧ (a : ℝ) < e i * N ∧ a < N ∧
        ∀ y, N ≤ y → y ∈ S → rank a < rank y
  have hQ : ∀ i S, Permutable S → ∀ᶠ N in atTop, Q i S N := by
    intro i S hS
    obtain ⟨rank, hrank, hanchors⟩ := hS.eventually_old_residue_anchors modulus (he i)
    filter_upwards [hP i S hS, hanchors] with N hp ha
    exact ⟨hp, rank, hrank, ha⟩
  obtain ⟨S, N, hS, hN, hSN, hNlim, hwhole, hclasses⟩ :=
    exists_extremal_residue_windows C modulus hC hm Q hQ
  have hexRank : ∀ i, ∃ rank : ℕ → ℕ, Admissible (S i) rank ∧
      ∀ r : Fin modulus, (∃ a ∈ S i, a % modulus = r.val) →
        ∃ a ∈ S i, a % modulus = r.val ∧ (a : ℝ) < e i * N i ∧ a < N i ∧
          ∀ y, N i ≤ y → y ∈ S i → rank a < rank y := fun i => (hSN i).2
  choose rank hrank hanchor using hexRank
  have hexAnchor : ∀ i (r : Fin modulus), ∃ a : ℕ,
      (∃ b ∈ S i, b % modulus = r.val) →
        a ∈ S i ∧ a % modulus = r.val ∧ (a : ℝ) < e i * N i ∧ a < N i ∧
          ∀ y, N i ≤ y → y ∈ S i → rank i a < rank i y := by
    intro i r
    by_cases hc : ∃ a ∈ S i, a % modulus = r.val
    · obtain ⟨a, haS, hamod, hasmall, haN, habefore⟩ := hanchor i r hc
      exact ⟨a, fun _ => ⟨haS, hamod, hasmall, haN, habefore⟩⟩
    · exact ⟨0, fun h => False.elim (hc h)⟩
  choose anchor ha using hexAnchor
  have hnonempty := eventually_residue_classes_nonempty_of_window_limits hvalue hclasses
  have hanchors : ∀ᶠ i in atTop, ∀ r : Fin modulus,
      anchor i r ∈ S i ∧ anchor i r % modulus = r.val ∧
      (anchor i r : ℝ) < e i * N i ∧ anchor i r < N i ∧
        ∀ y, N i ≤ y → y ∈ S i → rank i (anchor i r) < rank i y := by
    filter_upwards [hnonempty] with i hi
    exact fun r => ha i r (hi r)
  have heps : Tendsto e atTop (nhds 0) := by
    have ht : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun i => by linarith) tendsto_natCast_atTop_atTop
    exact ht.const_div_atTop 1
  refine ⟨S, N, rank, anchor, hS, hrank, hN, (fun i => (hSN i).1), hNlim, hwhole, hclasses, ?_, ?_⟩
  · intro r
    apply squeeze_zero' (Eventually.of_forall (fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) _ heps
    filter_upwards [hanchors, hNlim.eventually_gt_atTop 0] with i hi hpos
    have hposR : (0 : ℝ) < N i := by exact_mod_cast hpos
    exact ((div_lt_iff₀ hposR).mpr (hi r).2.2.1).le
  · exact hanchors.mono (fun i hi r => ⟨(hi r).1, (hi r).2.1, (hi r).2.2.2.1, (hi r).2.2.2.2⟩)

theorem eventually_residue_classes_nonempty_of_initial_limits
    {S : ℕ → Set ℕ} {X : ℕ → ℕ} {q : ℕ} {v : ℝ}
    (hv : 0 < v)
    (hlim : ∀ r : Fin q, Tendsto (fun i => residueDensityRatio (S i) (X i) q r) atTop (nhds v)) :
    ∀ᶠ i in atTop, ∀ r : Fin q, ∃ a ∈ S i, a % q = r.val := by
  apply eventually_all.mpr
  intro r
  have hpositive := (tendsto_order.mp (hlim r)).1 0 hv
  filter_upwards [hpositive] with i hi
  apply exists_residue_mem_of_residueCount_pos (X := X i) r.isLt
  by_contra h
  have hz : residueCount (S i) (X i) q r = 0 := by omega
  simp [residueDensityRatio, hz] at hi

/-- Initial extremal segments have old anchors before an initial buffer of vanishing relative size. -/
theorem exists_anchored_extremal_initials (modulus : ℕ) (hm : 0 < modulus)
    (hvalue : 0 < alpha) (P : ℕ → Set ℕ → ℕ → Prop)
    (hP : ∀ i S, Permutable S → ∀ᶠ X in atTop, P i S X) :
    ∃ (S : ℕ → Set ℕ) (X buffer : ℕ → ℕ) (rank : ℕ → ℕ → ℕ) (anchor : ℕ → Fin modulus → ℕ),
      (∀ i, Permutable (S i)) ∧ (∀ i, Admissible (S i) (rank i)) ∧
      (∀ i, i + 1 ≤ buffer i) ∧ (∀ i, P i (S i) (X i)) ∧ Tendsto X atTop atTop ∧
      Tendsto (fun i => densityRatio (S i) (X i)) atTop (nhds alpha) ∧
      (∀ r : Fin modulus, Tendsto (fun i => residueDensityRatio (S i) (X i) modulus r) atTop (nhds alpha)) ∧
      Tendsto (fun i => (buffer i : ℝ) / X i) atTop (nhds 0) ∧
      ∀ᶠ i in atTop, ∀ r : Fin modulus,
        anchor i r ∈ S i ∧ anchor i r % modulus = r.val ∧ anchor i r < buffer i ∧
          ∀ y, buffer i ≤ y → y ∈ S i → rank i (anchor i r) < rank i y := by
  let Q := fun i (S : Set ℕ) X => P i S X ∧ (i + 1) ^ 2 ≤ X ∧
    ∃ rank : ℕ → ℕ, Admissible S rank ∧
      ∀ r : Fin modulus, (∃ a ∈ S, a % modulus = r.val) →
        ∃ a ∈ S, a % modulus = r.val ∧ a < X / (i + 1) ∧
          ∀ y, X / (i + 1) ≤ y → y ∈ S → rank a < rank y
  have hQ : ∀ i S, Permutable S → ∀ᶠ X in atTop, Q i S X := by
    intro i S hS
    obtain ⟨rank, hrank, hanchors⟩ := hS.eventually_old_residue_anchors modulus (by norm_num : (0 : ℝ) < 1)
    have hdiv := tendsto_nat_div_const (i + 1) (by omega)
    filter_upwards [hP i S hS, eventually_ge_atTop ((i + 1) ^ 2), hdiv.eventually hanchors] with X hp hx ha
    refine ⟨hp, hx, rank, hrank, ?_⟩
    intro r hr
    obtain ⟨a, haS, hamod, _, habuffer, habefore⟩ := ha r hr
    exact ⟨a, haS, hamod, habuffer, habefore⟩
  obtain ⟨S, X, hS, hX, hSX, hXlim, hwhole, hclasses⟩ := exists_extremal_residue_initials modulus hm Q hQ
  let buffer := fun i => X i / (i + 1)
  have hbuffer : ∀ i, i + 1 ≤ buffer i := by
    intro i
    apply (Nat.le_div_iff_mul_le (by omega : 0 < i + 1)).mpr
    simpa only [pow_two] using (hSX i).2.1
  have hXpos : ∀ i, 0 < X i := by
    intro i
    have hh := (hSX i).2.1
    exact (pow_pos (Nat.zero_lt_succ i) 2).trans_le hh
  have hexRank : ∀ i, ∃ rank : ℕ → ℕ, Admissible (S i) rank ∧
      ∀ r : Fin modulus, (∃ a ∈ S i, a % modulus = r.val) →
        ∃ a ∈ S i, a % modulus = r.val ∧ a < buffer i ∧
          ∀ y, buffer i ≤ y → y ∈ S i → rank a < rank y := fun i => (hSX i).2.2
  choose rank hrank hanchor using hexRank
  have hexAnchor : ∀ i (r : Fin modulus), ∃ a : ℕ,
      (∃ b ∈ S i, b % modulus = r.val) →
        a ∈ S i ∧ a % modulus = r.val ∧ a < buffer i ∧
          ∀ y, buffer i ≤ y → y ∈ S i → rank i a < rank i y := by
    intro i r
    by_cases hc : ∃ a ∈ S i, a % modulus = r.val
    · obtain ⟨a, haS, hamod, hasmall, habefore⟩ := hanchor i r hc
      exact ⟨a, fun _ => ⟨haS, hamod, hasmall, habefore⟩⟩
    · exact ⟨0, fun h => False.elim (hc h)⟩
  choose anchor ha using hexAnchor
  have hnonempty := eventually_residue_classes_nonempty_of_initial_limits hvalue hclasses
  have heps : Tendsto (fun i : ℕ => (1 : ℝ) / (i + 1)) atTop (nhds 0) := by
    have ht : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun i => by linarith) tendsto_natCast_atTop_atTop
    exact ht.const_div_atTop 1
  refine ⟨S, X, buffer, rank, anchor, hS, hrank, hbuffer, (fun i => (hSX i).1), hXlim, hwhole, hclasses, ?_, ?_⟩
  · apply squeeze_zero (fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ heps
    intro i
    have hXR : (0 : ℝ) < X i := by exact_mod_cast hXpos i
    have hiR : (0 : ℝ) < i + 1 := by positivity
    apply (div_le_div_iff₀ hXR hiR).mpr
    have hbound : buffer i * (i + 1) ≤ X i := Nat.div_mul_le_self _ _
    have hreal : (buffer i : ℝ) * ((i + 1 : ℕ) : ℝ) ≤ (X i : ℝ) := by exact_mod_cast hbound
    simpa only [Nat.cast_add, Nat.cast_one, one_mul] using hreal
  · filter_upwards [hnonempty] with i hi
    exact fun r => ha i r (hi r)

end
end Erdos197Density

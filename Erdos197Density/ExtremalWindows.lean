import Erdos197Density.WindowDensity
import Erdos197Density.Counting
import Erdos197Density.Rank
import Erdos197Density.Residues

namespace Erdos197Density

open Filter
open scoped Topology
noncomputable section
open Classical

@[simp] theorem intervalCount_positives (a b : ℕ) :
    intervalCount Positives a b = b + 1 - max 1 a := by
  unfold intervalCount
  have hfilter : (Finset.Icc (max 1 a) b).filter (· ∈ Positives) = Finset.Icc (max 1 a) b := by
    apply Finset.filter_eq_self.mpr
    intro n hn
    exact (le_max_left 1 a).trans (Finset.mem_Icc.mp hn).1
  rw [hfilter, Nat.card_Icc]

theorem intervalCount_le_positives (S : Set ℕ) (a b : ℕ) :
    intervalCount S a b ≤ intervalCount Positives a b := by
  rw [intervalCount_positives]
  exact intervalCount_le S a b

theorem windowDensityRatio_nonneg (S : Set ℕ) (ratio : ℝ) (N : ℕ) :
    0 ≤ windowDensityRatio S ratio N := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem windowDensityRatio_le_one (S : Set ℕ) (ratio : ℝ) (N : ℕ) :
    windowDensityRatio S ratio N ≤ 1 := by
  unfold windowDensityRatio
  by_cases hzero : intervalCount Positives N ⌊ratio * N⌋₊ = 0
  · simp [hzero]
  · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hzero)).mpr
    exact_mod_cast intervalCount_le_positives S N ⌊ratio * N⌋₊

theorem windowDensityRatio_bddAbove (S : Set ℕ) (ratio : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (windowDensityRatio S ratio) :=
  isBoundedUnder_of_eventually_le (Eventually.of_forall (windowDensityRatio_le_one S ratio))

theorem windowDensityRatio_bddBelow (S : Set ℕ) (ratio : ℝ) :
    IsBoundedUnder (· ≥ ·) atTop (windowDensityRatio S ratio) :=
  isBoundedUnder_of_eventually_le (α := ℝᵒᵈ)
    (Eventually.of_forall (windowDensityRatio_nonneg S ratio))

theorem upperWindowDensity_nonneg (S : Set ℕ) (ratio : ℝ) : 0 ≤ upperWindowDensity S ratio := by
  change 0 ≤ limsup (windowDensityRatio S ratio) atTop
  apply le_limsup_of_le (windowDensityRatio_bddAbove S ratio)
  intro b hb
  obtain ⟨N, hN⟩ := hb.exists
  exact (windowDensityRatio_nonneg S ratio N).trans hN

theorem upperWindowDensity_le_one (S : Set ℕ) (ratio : ℝ) : upperWindowDensity S ratio ≤ 1 :=
  limsup_le_of_le (windowDensityRatio_bddBelow S ratio).isCoboundedUnder_le
    (Eventually.of_forall (windowDensityRatio_le_one S ratio))

@[simp] theorem windowDensityRatio_empty (ratio : ℝ) (N : ℕ) :
    windowDensityRatio ∅ ratio N = 0 := by simp [windowDensityRatio]

@[simp] theorem upperWindowDensity_empty (ratio : ℝ) : upperWindowDensity ∅ ratio = 0 := by
  change limsup (fun N => windowDensityRatio ∅ ratio N) atTop = 0
  simp only [windowDensityRatio_empty, limsup_const]

theorem upperWindowDensities_bddAbove (ratio : ℝ) :
    BddAbove {d : ℝ | ∃ S, Permutable S ∧ upperWindowDensity S ratio = d} := by
  refine ⟨1, ?_⟩
  rintro d ⟨S, _, rfl⟩
  exact upperWindowDensity_le_one S ratio

theorem Permutable.upperWindowDensity_le_sigma {S : Set ℕ} (hS : Permutable S) (ratio : ℝ) :
    upperWindowDensity S ratio ≤ sigma ratio :=
  le_csSup (upperWindowDensities_bddAbove ratio) ⟨S, hS, rfl⟩

theorem sigma_nonneg (ratio : ℝ) : 0 ≤ sigma ratio := by
  simpa using permutable_empty.upperWindowDensity_le_sigma ratio

theorem sigma_le_one (ratio : ℝ) : sigma ratio ≤ 1 := by
  apply csSup_le (s := {d : ℝ | ∃ S, Permutable S ∧ upperWindowDensity S ratio = d})
  · exact ⟨0, ∅, permutable_empty, upperWindowDensity_empty ratio⟩
  · rintro d ⟨S, _, rfl⟩
    exact upperWindowDensity_le_one S ratio

/-- An extremal window can satisfy any additional eventual condition for each set. -/
theorem exists_extremal_window (ratio : ℝ) {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ)
    (P : Set ℕ → ℕ → Prop) (hP : ∀ S, Permutable S → ∀ᶠ N in atTop, P S N) :
    ∃ S : Set ℕ, Permutable S ∧ ∃ N : ℕ, N₀ ≤ N ∧ P S N ∧
      sigma ratio - ε < windowDensityRatio S ratio N ∧
      windowDensityRatio S ratio N < sigma ratio + ε := by
  have hnonempty : {d : ℝ | ∃ S, Permutable S ∧ upperWindowDensity S ratio = d}.Nonempty :=
    ⟨0, ∅, permutable_empty, upperWindowDensity_empty ratio⟩
  obtain ⟨d, ⟨S, hS, rfl⟩, hd⟩ :=
    (lt_csSup_iff (upperWindowDensities_bddAbove ratio) hnonempty).mp
      (show sigma ratio - ε < sigma ratio by linarith)
  have hfreq := frequently_lt_of_lt_limsup (windowDensityRatio_bddBelow S ratio).isCoboundedUnder_le hd
  have hupper : ∀ᶠ N in atTop, windowDensityRatio S ratio N < sigma ratio + ε :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt (hS.upperWindowDensity_le_sigma ratio) (by linarith))
      (windowDensityRatio_bddAbove S ratio)
  obtain ⟨N, hlow, hu, hp, hn⟩ :=
    (hfreq.and_eventually (hupper.and ((hP S hS).and (eventually_ge_atTop N₀)))).exists
  exact ⟨S, hS, N, hn, hp, hlow, hu⟩

/-- The initial-segment extremal parameter admits the same selection principle. -/
theorem exists_extremal_initial {ε : ℝ} (hε : 0 < ε) (X₀ : ℕ)
    (P : Set ℕ → ℕ → Prop) (hP : ∀ S, Permutable S → ∀ᶠ X in atTop, P S X) :
    ∃ S : Set ℕ, Permutable S ∧ ∃ X : ℕ, X₀ ≤ X ∧ P S X ∧
      alpha - ε < densityRatio S X ∧ densityRatio S X < alpha + ε := by
  have hnonempty : {d : ℝ | ∃ S, Permutable S ∧ upperDensity S = d}.Nonempty :=
    ⟨0, ∅, permutable_empty, upperDensity_empty⟩
  obtain ⟨d, ⟨S, hS, rfl⟩, hd⟩ := (lt_csSup_iff upperDensities_bddAbove hnonempty).mp
    (show alpha - ε < alpha by linarith)
  have hfreq := frequently_lt_of_lt_limsup (densityRatio_bddBelow S).isCoboundedUnder_le hd
  have hupper : ∀ᶠ X in atTop, densityRatio S X < alpha + ε :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hS.upperDensity_le_alpha (by linarith))
      (densityRatio_bddAbove S)
  obtain ⟨X, hlow, hu, hp, hx⟩ :=
    (hfreq.and_eventually (hupper.and ((hP S hS).and (eventually_ge_atTop X₀)))).exists
  exact ⟨S, hS, X, hx, hp, hlow, hu⟩

/-- Pulling back one arithmetic class preserves the admissible ordering. -/
theorem Permutable.residueTrace {S : Set ℕ} (hS : Permutable S) (q r : ℕ) (hq : 0 < q) :
    Permutable (ResidueTrace S q r) := by
  obtain ⟨hpos, rank, hrank⟩ := hS
  refine ⟨fun _ hn => hn.1, (fun n => rank (r + q * n)), ?_⟩
  apply (hrank.affine r q hq).mono
  intro n hn
  simpa only [Set.mem_preimage, Nat.add_comm] using hn.2

end
end Erdos197Density

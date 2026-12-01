import Erdos197Density.NominalIntervals

namespace Erdos197Density.PhaseEvolution

theorem rightEndpoint_unique_physical (F : PhaseEvolution)
    (hone : ∀ k, (1 : ℚ) ∈ F.phases k)
    (hbounds : ∀ k a, a ∈ F.phases k → (1 : ℚ) ≤ a ∧ a < 2)
    {n : ℕ} (hn : 0 < n) {b : ℚ} (hb : F.rightEndpoint (layer n) (phase n) b) :
    let D := (2 : ℝ) ^ layer n * (b : ℝ)
    F.physicalBoundary D ∧ (n : ℝ) < D ∧
      ∀ Q : ℝ, F.physicalBoundary Q → (n : ℝ) < Q → Q ≤ D → Q = D := by
  let k := layer n
  let P : ℝ := 2 ^ k
  let D := P * (b : ℝ)
  have hP : 0 < P := by dsimp [P]; positivity
  have hnP : P ≤ (n : ℝ) := by
    change (2 : ℝ) ^ layer n ≤ n
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hn)
  have hphase : (n : ℝ) = P * (phase n : ℝ) := by
    dsimp [P, k, phase]
    push_cast
    field_simp
  have hbefore : (phase n : ℝ) < (b : ℝ) := (Rat.cast_lt (K := ℝ)).mpr hb.2.1
  have hnD : (n : ℝ) < D := by dsimp [D]; rw [hphase]; nlinarith
  have hb2 : (b : ℝ) ≤ 2 := by
    rcases Finset.mem_insert.mp hb.1 with he | hmem
    · subst b
      norm_num
    · exact (by exact_mod_cast (hbounds k b hmem).2 : (b : ℝ) < 2).le
  have hDupper : D ≤ 2 * P := by dsimp [D]; nlinarith
  have hD : F.physicalBoundary D := by
    rcases Finset.mem_insert.mp hb.1 with he | hmem
    · refine ⟨k + 1, 1, hone _, ?_⟩
      simp [D, P, he, pow_succ]
    · exact ⟨k, b, hmem, rfl⟩
  refine ⟨hD, hnD, ?_⟩
  intro Q hQ hnQ hQD
  obtain ⟨l, a, ha, hQa⟩ := hQ
  have haR : (1 : ℝ) ≤ a ∧ (a : ℝ) < 2 := by exact_mod_cast hbounds l a ha
  have hQlower : (2 : ℝ) ^ l ≤ Q := by
    rw [hQa]
    nlinarith [show (0 : ℝ) < 2 ^ l by positivity]
  have hQupper : Q < (2 : ℝ) ^ (l + 1) := by
    rw [hQa, pow_succ]
    nlinarith [show (0 : ℝ) < 2 ^ l by positivity]
  rcases lt_trichotomy l k with hl | hl | hl
  · have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hl)
    change (2 : ℝ) ^ (l + 1) ≤ P at hpow
    linarith
  · rw [hl] at ha hQa
    have hbeforeA : phase n < a := by
      apply (Rat.cast_lt (K := ℝ)).mp
      rw [hphase, hQa] at hnQ
      nlinarith
    have hbLeA := hb.2.2 a (Finset.mem_insert_of_mem ha) hbeforeA
    have haLeB : a ≤ b := by
      apply (Rat.cast_le (K := ℝ)).mp
      rw [hQa] at hQD
      nlinarith
    have heq : a = b := le_antisymm haLeB hbLeA
    rw [hQa, heq]
  · have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hl)
    have hDleQ : D ≤ Q := by
      rw [pow_succ] at hpow
      change P * 2 ≤ (2 : ℝ) ^ l at hpow
      linarith
    exact le_antisymm hQD hDleQ

end Erdos197Density.PhaseEvolution

namespace Erdos197Density.PhaseGrid

/-- The right-hand endpoint of a nominal leaf carries the opposite nominal color. -/
theorem evolution_rightEndpoint_opposite {n : ℕ} (hn : 0 < n) {b : ℚ}
    (hb : evolution.rightEndpoint (PhaseEvolution.layer n) (PhaseEvolution.phase n) b) :
    evolution.nominalColorReal ((2 : ℝ) ^ PhaseEvolution.layer n * (b : ℝ)) ≠
      evolution.nominalColor n := by
  have hphysical := evolution.rightEndpoint_unique_physical evolution_one_mem evolution_phase_bounds hn hb
  have hne := evolution_nominalColorReal_ne_of_unique_boundary
    (by exact_mod_cast hn : (1 : ℝ) ≤ n) hphysical.2.1 hphysical.1 hphysical.2.2
  simpa only [evolution.nominalColorReal_natCast] using hne.symm

end Erdos197Density.PhaseGrid

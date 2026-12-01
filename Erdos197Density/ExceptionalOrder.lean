import Erdos197Density.ExceptionalGroupOrder
import Erdos197Density.BoundaryUpper
import Erdos197Density.Rank

namespace Erdos197Density.PhaseGrid

/-- The actual exceptional set has an admissible natural-valued rank after a fixed tail cut. -/
theorem eventually_exceptional_permutable : ∃ tail₀ : ℕ, ∀ tailIndex : ℕ, tail₀ ≤ tailIndex →
    Permutable (evolution.exceptional tailIndex) := by
  classical
  obtain ⟨T, hT⟩ := eventually_groupSupport_pairwiseDisjoint
  obtain ⟨XT, hXT⟩ := eventually_transferred_upper_same_group
  obtain ⟨XB, hXB⟩ := eventually_boundary_upper_classification
  obtain ⟨XC, hXC⟩ := eventually_elementCenter_eq
  let cutoff := max 4 (max XT (max XB XC))
  refine ⟨max T cutoff, ?_⟩
  intro tailIndex htail
  have htailT : T ≤ tailIndex := (le_max_left _ _).trans htail
  have htailCut : cutoff ≤ tailIndex := (le_max_right _ _).trans htail
  have hM : cutoff ≤ stageBoundary tailIndex :=
    htailCut.trans stageBoundary_strictMono.le_apply
  have hM4 : 4 ≤ stageBoundary tailIndex := by dsimp [cutoff] at hM; omega
  have hMXT : XT ≤ stageBoundary tailIndex := by dsimp [cutoff] at hM; omega
  have hMXB : XB ≤ stageBoundary tailIndex := by dsimp [cutoff] at hM; omega
  have hMXC : XC ≤ stageBoundary tailIndex := by dsimp [cutoff] at hM; omega
  have hdis := hT tailIndex htailT
  let S : Set ℕ := evolution.transferred ∩ Set.Ici (stageBoundary tailIndex)
  let group := evolution.exceptionalGroupIndex tailIndex
  let localKey := evolution.exceptionalLocalKey tailIndex
  have hphysical : Admissible S (keyRank S (groupKey group localKey)) := by
    apply grouped_admissible
    · intro j
      exact (evolution.exceptionalLocalKey_injective tailIndex).injOn
    · intro j
      apply (evolution.exceptionalGroupIndex_finite evolution_phase_bounds evolution_child_stage
        tailIndex hM4 j).subset
      rintro n ⟨hn, hgroup⟩
      exact ⟨hn, hgroup.le⟩
    · intro x y z hx hy hz hxy hap
      have hxXT : XT ≤ x := hMXT.trans hx.2
      have hxXB : XB ≤ x := hMXB.trans hx.2
      have hyz : y < z := by omega
      have hop : ∀ s : ℕ,
          x ∈ evolution.rawGroupSupport (.operation s) →
          y ∈ evolution.rawGroupSupport (.operation s) →
          z ∈ evolution.rawGroupSupport (.operation s) →
          (group x = group y ∧ group y = group z ∧
            (localKey y < localKey x ↔ localKey y < localKey z)) ∨
          (group x < group y ∧ group y = group z ∧ localKey z < localKey y) := by
        intro s hxs hys hzs
        have hxs' : x ∈ evolution.groupSupport tailIndex (.operation s) := ⟨hxs, hx.2⟩
        have hys' : y ∈ evolution.groupSupport tailIndex (.operation s) := ⟨hys, hy.2⟩
        have hzs' : z ∈ evolution.groupSupport tailIndex (.operation s) := ⟨hzs, hz.2⟩
        have hownerX := evolution.elementGroup_eq_of_mem hdis hxs'
        have hownerY := evolution.elementGroup_eq_of_mem hdis hys'
        have hownerZ := evolution.elementGroup_eq_of_mem hdis hzs'
        have hgX := evolution.exceptionalGroupIndex_eq_of_mem hdis hxs'
        have hgY := evolution.exceptionalGroupIndex_eq_of_mem hdis hys'
        have hgZ := evolution.exceptionalGroupIndex_eq_of_mem hdis hzs'
        refine Or.inl ⟨hgX.trans hgY.symm, hgY.trans hgZ.symm, ?_⟩
        simpa [localKey, PhaseEvolution.exceptionalLocalKey, hownerX, hownerY, hownerZ,
          Prod.Lex.lt_iff] using binaryAddress_mid hxy hap
      have hsingle : ∀ k : ℕ, ∀ a : ℚ,
          x ∈ evolution.boundaryInterval k a → y ∈ evolution.boundaryInterval k a →
          z ∈ evolution.boundaryInterval k a →
          (group x = group y ∧ group y = group z ∧
            (localKey y < localKey x ↔ localKey y < localKey z)) ∨
          (group x < group y ∧ group y = group z ∧ localKey z < localKey y) := by
        intro k a hxI hyI hzI
        obtain ⟨label, hlabel⟩ := evolution.boundaryInterval_has_group k a
        have hxs : x ∈ evolution.groupSupport tailIndex label := ⟨hlabel hxI, hx.2⟩
        have hys : y ∈ evolution.groupSupport tailIndex label := ⟨hlabel hyI, hy.2⟩
        have hzs : z ∈ evolution.groupSupport tailIndex label := ⟨hlabel hzI, hz.2⟩
        have hownerX := evolution.elementGroup_eq_of_mem hdis hxs
        have hownerY := evolution.elementGroup_eq_of_mem hdis hys
        have hownerZ := evolution.elementGroup_eq_of_mem hdis hzs
        have hgX := evolution.exceptionalGroupIndex_eq_of_mem hdis hxs
        have hgY := evolution.exceptionalGroupIndex_eq_of_mem hdis hys
        have hgZ := evolution.exceptionalGroupIndex_eq_of_mem hdis hzs
        have hcenterX := hXC x (hMXC.trans hx.2) k a hxI
        have hcenterY := hXC y (hMXC.trans hy.2) k a hyI
        have hcenterZ := hXC z (hMXC.trans hz.2) k a hzI
        refine Or.inl ⟨hgX.trans hgY.symm, hgY.trans hgZ.symm, ?_⟩
        simpa [localKey, PhaseEvolution.exceptionalLocalKey, hownerX, hownerY, hownerZ,
          hcenterX, hcenterY, hcenterZ, Prod.Lex.lt_iff] using binaryAddress_mid hxy hap
      have hchange : ∀ s : ℕ,
          y ∈ evolution.rawGroupSupport (.change s) → z ∈ evolution.rawGroupSupport (.change s) →
          evolution.elementCenter y < evolution.elementCenter z →
          (∀ n : ℕ, n ∈ evolution.rawGroupSupport (.change s) → x < n) →
          (group x = group y ∧ group y = group z ∧
            (localKey y < localKey x ↔ localKey y < localKey z)) ∨
          (group x < group y ∧ group y = group z ∧ localKey z < localKey y) := by
        intro s hys hzs hcenter hbefore
        have hys' : y ∈ evolution.groupSupport tailIndex (.change s) := ⟨hys, hy.2⟩
        have hzs' : z ∈ evolution.groupSupport tailIndex (.change s) := ⟨hzs, hz.2⟩
        have hownerY := evolution.elementGroup_eq_of_mem hdis hys'
        have hownerZ := evolution.elementGroup_eq_of_mem hdis hzs'
        have hgY := evolution.exceptionalGroupIndex_eq_of_mem hdis hys'
        have hgZ := evolution.exceptionalGroupIndex_eq_of_mem hdis hzs'
        have hminmem := evolution.groupMinimum_mem tailIndex (.change s) ⟨y, hys'⟩
        have hxmin : x < evolution.groupMinimum tailIndex (.change s) := hbefore _ hminmem.1
        have hxowner := evolution.elementGroup_spec tailIndex evolution_child_stage hx.1 hx.2
        have hminx : group x ≤ x := evolution.groupMinimum_le tailIndex _ hxowner
        refine Or.inr ⟨hminx.trans_lt (by simpa only [group, hgY] using hxmin), hgY.trans hgZ.symm, ?_⟩
        dsimp only [localKey]
        simp only [PhaseEvolution.exceptionalLocalKey, hownerY, hownerZ]
        exact Prod.Lex.lt_iff.mpr (Or.inl hcenter)
      by_cases hnonG : y ∉ evolution.boundaryPoints ∨ z ∉ evolution.boundaryPoints
      · obtain ⟨s, _, hxs, hys, hzs⟩ := hXT x y z hxXT hx.1 hy.1 hz.1 hxy hap hnonG
        exact hop s hxs hys hzs
      · push Not at hnonG
        rcases hXB x y z hxXB hx.1 hnonG.1 hnonG.2 hxy hap with
          ⟨s, _, hxs, hys, hzs⟩ | ⟨k, a, hxI, hyI, hzI⟩ | ⟨s, _, hys, hzs, hcenter, hbefore⟩
        · exact hop s hxs hys hzs
        · exact hsingle k a hxI hyI hzI
        · exact hchange s hys hzs hcenter hbefore
  let shift := stageBoundary tailIndex - 1
  have hAffine := hphysical.affine shift 1 (by decide)
  refine ⟨fun n hn => hn.1, _, hAffine.mono ?_⟩
  intro n hn
  have hpoint : shift + 1 * n = PhaseEvolution.liftedPoint tailIndex n := by
    dsimp [shift, PhaseEvolution.liftedPoint]
    omega
  change shift + 1 * n ∈ S
  rw [hpoint]
  refine ⟨hn.2, ?_⟩
  unfold PhaseEvolution.liftedPoint
  have hnpos := hn.1
  change stageBoundary tailIndex ≤ n + stageBoundary tailIndex - 1
  omega

end Erdos197Density.PhaseGrid

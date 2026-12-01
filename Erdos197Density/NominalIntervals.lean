import Erdos197Density.NominalGeometry
import Erdos197Density.ExceptionalBasic

namespace Erdos197Density.PhaseEvolution

open Classical

theorem realLayer_natCast (n : ℕ) : realLayer (n : ℝ) = layer n := by
  simp only [realLayer, layer, Nat.floor_natCast]

theorem nominalAtReal_ratCast (F : PhaseEvolution) (k : ℕ) (u : ℚ) :
    F.nominalAtReal k (u : ℝ) = F.nominalAt k u := by
  have he : (F.phases k).filter (fun a : ℚ => (a : ℝ) ≤ (u : ℝ)) =
      (F.phases k).filter (· ≤ u) :=
    Finset.filter_congr fun _ _ => Rat.cast_le
  simp only [nominalAtReal, nominalAt, leafIndex, he]
  rfl

theorem nominalColorReal_natCast (F : PhaseEvolution) (n : ℕ) :
    F.nominalColorReal (n : ℝ) = F.nominalColor n := by
  have hphase : (n : ℝ) / (2 : ℝ) ^ layer n = ((phase n : ℚ) : ℝ) := by
    unfold phase
    push_cast
    rfl
  simp only [nominalColorReal, nominalColor, realLayer_natCast, hphase, nominalAtReal_ratCast]

theorem realLayer_of_bounds {v : ℝ} (k : ℕ) (hlower : (2 : ℝ) ^ k ≤ v)
    (hupper : v < (2 : ℝ) ^ (k + 1)) : realLayer v = k := by
  unfold realLayer
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · apply Nat.le_floor
    exact_mod_cast hlower
  · apply (Nat.floor_lt (show 0 ≤ v from (show 0 ≤ (2 : ℝ) ^ k by positivity).trans hlower)).mpr
    exact_mod_cast hupper

theorem realLayer_bounds {v : ℝ} (hv : 1 ≤ v) :
    (2 : ℝ) ^ realLayer v ≤ v ∧ v < (2 : ℝ) ^ (realLayer v + 1) := by
  have hfloor : 0 < ⌊v⌋₊ := Nat.floor_pos.mpr hv
  have hlower : (2 : ℝ) ^ realLayer v ≤ (⌊v⌋₊ : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hfloor)
  have hupper : (⌊v⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (realLayer v + 1) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊v⌋₊)
  exact ⟨hlower.trans (Nat.floor_le (by linarith)), (Nat.lt_floor_add_one v).trans_le hupper⟩

theorem realLayer_monotone : Monotone realLayer := Nat.log_monotone.comp Nat.floor_mono

theorem realLayer_double {v : ℝ} (hv : 1 ≤ v) : realLayer (2 * v) = realLayer v + 1 := by
  have hb := realLayer_bounds hv
  apply realLayer_of_bounds
  · rw [pow_succ]
    linarith only [hb.1]
  · rw [show realLayer v + 1 + 1 = (realLayer v + 1) + 1 by omega, pow_succ]
    linarith only [hb.2]

theorem realPhase_bounds {v : ℝ} (hv : 1 ≤ v) :
    1 ≤ v / (2 : ℝ) ^ realLayer v ∧ v / (2 : ℝ) ^ realLayer v < 2 := by
  have hb := realLayer_bounds hv
  have hp : (0 : ℝ) < 2 ^ realLayer v := by positivity
  constructor
  · exact (one_le_div hp).mpr hb.1
  · apply (div_lt_iff₀ hp).mpr
    simpa only [pow_succ, mul_comm] using hb.2

/-- Without a physical boundary in `(u,v]`, the nominal color is constant. -/
theorem nominalColorReal_eq_of_no_boundary (F : PhaseEvolution)
    (hone : ∀ k, (1 : ℚ) ∈ F.phases k) {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v)
    (hno : ∀ Q : ℝ, u < Q → Q ≤ v → ¬ F.physicalBoundary Q) :
    F.nominalColorReal u = F.nominalColorReal v := by
  have hv : 1 ≤ v := hu.trans huv
  have hkl := realLayer_monotone huv
  have hsame : realLayer u = realLayer v := by
    by_contra he
    have hlt : realLayer u < realLayer v := lt_of_le_of_ne hkl he
    have hq : u < (2 : ℝ) ^ realLayer v :=
      (realLayer_bounds hu).2.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    exact hno _ hq (realLayer_bounds hv).1
      ⟨realLayer v, 1, hone _, by simp⟩
  have hphase : u / (2 : ℝ) ^ realLayer u ≤ v / (2 : ℝ) ^ realLayer u :=
    div_le_div_of_nonneg_right huv (by positivity)
  have hfilter : (F.phases (realLayer u)).filter (fun a : ℚ => (a : ℝ) ≤ u / (2 : ℝ) ^ realLayer u) =
      (F.phases (realLayer u)).filter (fun a : ℚ => (a : ℝ) ≤ v / (2 : ℝ) ^ realLayer u) := by
    apply Finset.filter_congr
    intro a ha
    constructor
    · exact fun h => h.trans hphase
    · intro hav
      by_contra hau
      have huQ : u < (2 : ℝ) ^ realLayer u * (a : ℝ) := by
        have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ realLayer u)).mp (lt_of_not_ge hau)
        nlinarith only [h]
      have hQv : (2 : ℝ) ^ realLayer u * (a : ℝ) ≤ v := by
        have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ realLayer u)).mp hav
        nlinarith only [h]
      exact hno _ huQ hQv ⟨realLayer u, a, ha, rfl⟩
  simp only [nominalColorReal, ← hsame, nominalAtReal, hfilter]

theorem exists_physicalBoundary_of_nominalColorReal_ne (F : PhaseEvolution)
    (hone : ∀ k, (1 : ℚ) ∈ F.phases k) {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v)
    (hne : F.nominalColorReal u ≠ F.nominalColorReal v) :
    ∃ Q : ℝ, F.physicalBoundary Q ∧ u < Q ∧ Q ≤ v := by
  by_contra! h
  apply hne
  apply nominalColorReal_eq_of_no_boundary F hone hu huv
  intro Q huQ hQv hQ
  exact not_lt_of_ge hQv (h Q hQ huQ)

end Erdos197Density.PhaseEvolution

namespace Erdos197Density.PhaseGrid

theorem evolution_nominalColorReal_eq_of_no_boundary {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v)
    (hno : ∀ Q : ℝ, u < Q → Q ≤ v → ¬ evolution.physicalBoundary Q) :
    evolution.nominalColorReal u = evolution.nominalColorReal v :=
  evolution.nominalColorReal_eq_of_no_boundary evolution_one_mem hu huv hno

end Erdos197Density.PhaseGrid

namespace Erdos197Density.PhaseEvolution

open Classical

theorem coe_phase (n : ℕ) : ((phase n : ℚ) : ℝ) = (n : ℝ) / (2 : ℝ) ^ layer n := by
  unfold phase
  push_cast
  rfl

theorem physicalBoundary_ge_one (F : PhaseEvolution)
    (hbounds : ∀ k a, a ∈ F.phases k → (1 : ℚ) ≤ a ∧ a < 2)
    {D : ℝ} (hD : F.physicalBoundary D) : 1 ≤ D := by
  obtain ⟨k, a, ha, rfl⟩ := hD
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (hbounds k a ha).1
  have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  nlinarith only [ha', hp]

theorem physicalBoundary_canonical (F : PhaseEvolution)
    (hbounds : ∀ k a, a ∈ F.phases k → (1 : ℚ) ≤ a ∧ a < 2)
    {D : ℝ} (hD : F.physicalBoundary D) :
    ∃ a ∈ F.phases (realLayer D), D = (2 : ℝ) ^ realLayer D * (a : ℝ) := by
  obtain ⟨k, a, ha, hD⟩ := hD
  have ha' : (1 : ℝ) ≤ a ∧ (a : ℝ) < 2 := by exact_mod_cast hbounds k a ha
  have hlayer : realLayer D = k := by
    apply realLayer_of_bounds
    · rw [hD]
      nlinarith [show (0 : ℝ) < 2 ^ k by positivity]
    · rw [hD, pow_succ]
      nlinarith [show (0 : ℝ) < 2 ^ k by positivity]
  exact ⟨a, by simpa only [hlayer] using ha, by simpa only [hlayer] using hD⟩

theorem nominalAtReal_succ_ne_of_phases_eq (F : PhaseEvolution) (k : ℕ) (u : ℝ)
    (hgrid : F.phases (k + 1) = F.phases k) :
    F.nominalAtReal (k + 1) u ≠ F.nominalAtReal k u := by
  unfold nominalAtReal
  rw [hgrid]
  dsimp only
  split_ifs with hnew hold
  · omega
  · simp
  · simp
  · omega

/-- A fixed phase grid gives opposite nominal colors at a point and its double. -/
theorem nominalColorReal_double_ne_of_phases_eq (F : PhaseEvolution) {v : ℝ} (hv : 1 ≤ v)
    (hgrid : F.phases (realLayer v + 1) = F.phases (realLayer v)) :
    F.nominalColorReal (2 * v) ≠ F.nominalColorReal v := by
  have hphase : (2 * v) / (2 : ℝ) ^ (realLayer v + 1) = v / (2 : ℝ) ^ realLayer v := by
    rw [pow_succ]
    field_simp
  unfold nominalColorReal
  rw [realLayer_double hv, hphase]
  exact nominalAtReal_succ_ne_of_phases_eq F _ _ hgrid

/-- A uniquely nearby boundary of the opposite right-hand color is the current leaf's right endpoint. -/
theorem rightEndpoint_of_nominalColor_ne_boundary (F : PhaseEvolution)
    (hone : ∀ k, (1 : ℚ) ∈ F.phases k)
    (hbounds : ∀ k a, a ∈ F.phases k → (1 : ℚ) ≤ a ∧ a < 2)
    {n : ℕ} (hn : 1 ≤ n) {D : ℝ} (hD : F.physicalBoundary D)
    (hcolor : F.nominalColor n ≠ F.nominalColorReal D)
    (hunique : ∀ Q : ℝ, F.physicalBoundary Q → min (n : ℝ) D < Q →
      Q ≤ max (n : ℝ) D → Q = D) :
    (n : ℝ) < D ∧ ∃ b : ℚ, F.rightEndpoint (layer n) (phase n) b ∧
      D = (2 : ℝ) ^ layer n * (b : ℝ) := by
  have hnReal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hleft : (n : ℝ) < D := by
    by_contra h
    have hDn : D ≤ n := le_of_not_gt h
    apply hcolor
    rw [← nominalColorReal_natCast]
    symm
    apply nominalColorReal_eq_of_no_boundary F hone (physicalBoundary_ge_one F hbounds hD) hDn
    intro Q hDQ hQn hQ
    have he := hunique Q hQ (by simpa only [min_eq_right hDn] using hDQ)
      (by simpa only [max_eq_left hDn] using hQn)
    linarith
  have huniq : ∀ Q : ℝ, F.physicalBoundary Q → (n : ℝ) < Q → Q ≤ D → Q = D := by
    intro Q hQ hnQ hQD
    exact hunique Q hQ (by simpa only [min_eq_left hleft.le] using hnQ)
      (by simpa only [max_eq_right hleft.le] using hQD)
  have hnlayer : (2 : ℝ) ^ layer n ≤ n ∧ (n : ℝ) < (2 : ℝ) ^ (layer n + 1) := by
    simpa only [realLayer_natCast] using realLayer_bounds hnReal
  have htop : F.physicalBoundary ((2 : ℝ) ^ (layer n + 1)) :=
    ⟨layer n + 1, 1, hone _, by simp⟩
  have hDtop : D ≤ (2 : ℝ) ^ (layer n + 1) := by
    by_contra h
    have htopD : (2 : ℝ) ^ (layer n + 1) < D := lt_of_not_ge h
    have he := huniq _ htop hnlayer.2 htopD.le
    linarith
  have hb : ∃ b : ℚ, b ∈ insert 2 (F.phases (layer n)) ∧ D = (2 : ℝ) ^ layer n * (b : ℝ) := by
    by_cases he : D = (2 : ℝ) ^ (layer n + 1)
    · refine ⟨2, Finset.mem_insert_self _ _, ?_⟩
      rw [he, pow_succ]
      norm_num
    · have hDlt : D < (2 : ℝ) ^ (layer n + 1) := lt_of_le_of_ne hDtop he
      have hlayer : realLayer D = layer n := realLayer_of_bounds _ (hnlayer.1.trans hleft.le) hDlt
      obtain ⟨b, hb, hDb⟩ := physicalBoundary_canonical F hbounds hD
      exact ⟨b, Finset.mem_insert_of_mem (by simpa only [hlayer] using hb),
        by simpa only [hlayer] using hDb⟩
  obtain ⟨b, hbmem, hDb⟩ := hb
  have hp : (0 : ℝ) < 2 ^ layer n := by positivity
  have hbphase : phase n < b := by
    apply (Rat.cast_lt (K := ℝ)).mp
    rw [coe_phase]
    apply (div_lt_iff₀ hp).mpr
    nlinarith only [hleft, hDb]
  refine ⟨hleft, b, ⟨hbmem, hbphase, ?_⟩, hDb⟩
  intro c hc hphasec
  rcases Finset.mem_insert.mp hc with rfl | hc
  · have hbReal : (b : ℝ) ≤ 2 := by
      rw [pow_succ] at hDtop
      nlinarith only [hDtop, hDb, hp]
    exact_mod_cast hbReal
  · by_contra hbc
    have hcb : (c : ℝ) < b := by exact_mod_cast lt_of_not_ge hbc
    have hnQ : (n : ℝ) < (2 : ℝ) ^ layer n * (c : ℝ) := by
      have hcReal : ((phase n : ℚ) : ℝ) < c := Rat.cast_lt.mpr hphasec
      rw [coe_phase] at hcReal
      have hm := (div_lt_iff₀ hp).mp hcReal
      nlinarith only [hm]
    have hQD : (2 : ℝ) ^ layer n * (c : ℝ) < D := by
      rw [hDb]
      exact mul_lt_mul_of_pos_left hcb hp
    have he := huniq _ ⟨layer n, c, hc, rfl⟩ hnQ hQD.le
    linarith

end Erdos197Density.PhaseEvolution

namespace Erdos197Density.PhaseEvolution

open Classical

/-- A phase leaf has the nominal color assigned to its left endpoint. -/
theorem nominalAtReal_eq_on_phaseLeaf (F : PhaseEvolution) {k : ℕ} {a b : ℚ}
    (hleaf : F.phaseLeaf k a b) {u : ℝ} (hau : (a : ℝ) ≤ u) (hub : u < b) :
    F.nominalAtReal k u = F.nominalAt k a := by
  have hfilter : (F.phases k).filter (fun c : ℚ => (c : ℝ) ≤ u) =
      (F.phases k).filter (fun c : ℚ => c ≤ a) := by
    apply Finset.filter_congr
    intro c hc
    constructor
    · intro hcu
      by_contra hca
      have hac : a < c := lt_of_not_ge hca
      have hbc := hleaf.2.2.2 c (Finset.mem_insert_of_mem hc) hac
      have hbcR : (b : ℝ) ≤ c := by exact_mod_cast hbc
      linarith
    · intro hca
      exact (show (c : ℝ) ≤ a by exact_mod_cast hca).trans hau
  simp only [nominalAtReal, nominalAt, leafIndex, hfilter]
  rfl

/-- Physical coordinates of a phase leaf lie in its dyadic layer and retain its left-endpoint color. -/
theorem nominalColorReal_eq_on_phaseLeaf (F : PhaseEvolution)
    (hbounds : ∀ k a, a ∈ F.phases k → (1 : ℚ) ≤ a ∧ a < 2)
    {k : ℕ} {a b : ℚ} (hleaf : F.phaseLeaf k a b) {v : ℝ}
    (hlower : (2 : ℝ) ^ k * (a : ℝ) ≤ v) (hupper : v < (2 : ℝ) ^ k * (b : ℝ)) :
    realLayer v = k ∧ F.nominalColorReal v = F.nominalAt k a := by
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast (hbounds k a hleaf.1).1
  have hb : (b : ℝ) ≤ 2 := by
    rcases Finset.mem_insert.mp hleaf.2.1 with rfl | hb
    · norm_num
    · exact_mod_cast (hbounds k b hb).2.le
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hklower : (2 : ℝ) ^ k ≤ v := by nlinarith only [ha, hlower, hp]
  have hkupper : v < (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; nlinarith only [hb, hupper, hp]
  have hlayer := realLayer_of_bounds k hklower hkupper
  refine ⟨hlayer, ?_⟩
  unfold nominalColorReal
  rw [hlayer]
  apply nominalAtReal_eq_on_phaseLeaf F hleaf
  · apply (le_div_iff₀ hp).mpr
    nlinarith only [hlower]
  · apply (div_lt_iff₀ hp).mpr
    nlinarith only [hupper]

theorem realLayer_pow_two (k : ℕ) : realLayer ((2 : ℝ) ^ k) = k := by
  apply realLayer_of_bounds k le_rfl
  rw [pow_succ]
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  linarith

end Erdos197Density.PhaseEvolution

namespace Erdos197Density.PhaseGrid

theorem evolution_rightEndpoint_of_nominalColor_ne_boundary
    {n : ℕ} (hn : 1 ≤ n) {D : ℝ} (hD : evolution.physicalBoundary D)
    (hcolor : evolution.nominalColor n ≠ evolution.nominalColorReal D)
    (hunique : ∀ Q : ℝ, evolution.physicalBoundary Q → min (n : ℝ) D < Q →
      Q ≤ max (n : ℝ) D → Q = D) :
    (n : ℝ) < D ∧ ∃ b : ℚ, evolution.rightEndpoint (PhaseEvolution.layer n) (PhaseEvolution.phase n) b ∧
      D = (2 : ℝ) ^ PhaseEvolution.layer n * (b : ℝ) :=
  evolution.rightEndpoint_of_nominalColor_ne_boundary evolution_one_mem evolution_phase_bounds hn hD hcolor hunique

theorem evolution_nominalColorReal_eq_on_phaseLeaf
    {k : ℕ} {a b : ℚ} (hleaf : evolution.phaseLeaf k a b) {v : ℝ}
    (hlower : (2 : ℝ) ^ k * (a : ℝ) ≤ v) (hupper : v < (2 : ℝ) ^ k * (b : ℝ)) :
    PhaseEvolution.realLayer v = k ∧ evolution.nominalColorReal v = evolution.nominalAt k a :=
  evolution.nominalColorReal_eq_on_phaseLeaf evolution_phase_bounds hleaf hlower hupper

end Erdos197Density.PhaseGrid

namespace Erdos197Density.PhaseEvolution

open Classical

private theorem nominalAtReal_ne_of_filter_card_succ (F : PhaseEvolution) (k : ℕ) (u v : ℝ)
    (hpos : 0 < ((F.phases k).filter (fun a : ℚ => (a : ℝ) ≤ u)).card)
    (hcard : ((F.phases k).filter (fun a : ℚ => (a : ℝ) ≤ v)).card =
      ((F.phases k).filter (fun a : ℚ => (a : ℝ) ≤ u)).card + 1) :
    F.nominalAtReal k u ≠ F.nominalAtReal k v := by
  unfold nominalAtReal
  dsimp only
  rw [hcard]
  split_ifs with hu hv
  · omega
  · simp
  · simp
  · omega

/-- The nominal color flips when a single physical boundary is crossed. -/
theorem nominalColorReal_ne_of_unique_boundary (F : PhaseEvolution)
    (hone : ∀ k, (1 : ℚ) ∈ F.phases k)
    (hbounds : ∀ k a, a ∈ F.phases k → (1 : ℚ) ≤ a ∧ a < 2)
    (hodd : ∀ k, (F.phases k).card % 2 = 1)
    {u D : ℝ} (hu : 1 ≤ u) (huD : u < D) (hD : F.physicalBoundary D)
    (hunique : ∀ Q : ℝ, F.physicalBoundary Q → u < Q → Q ≤ D → Q = D) :
    F.nominalColorReal u ≠ F.nominalColorReal D := by
  have hD1 : 1 ≤ D := hu.trans huD.le
  have hkl := realLayer_monotone huD.le
  rcases eq_or_lt_of_le hkl with hsame | hstep
  · obtain ⟨a, ha, hDa⟩ := physicalBoundary_canonical F hbounds hD
    rw [← hsame] at ha hDa
    let P : ℝ := (2 : ℝ) ^ realLayer u
    have hP : 0 < P := by dsimp [P]; positivity
    have hphaseD : D / P = (a : ℝ) := by rw [hDa]; dsimp [P]; field_simp
    have hbefore : u / P < (a : ℝ) := (div_lt_iff₀ hP).mpr (by dsimp [P]; nlinarith only [huD, hDa])
    let old : Finset ℚ := (F.phases (realLayer u)).filter (fun c : ℚ => (c : ℝ) ≤ u / P)
    have hpositive : 0 < old.card := by
      apply Finset.card_pos.mpr
      exact ⟨1, Finset.mem_filter.mpr ⟨hone _, by simpa only [Rat.cast_one] using (realPhase_bounds hu).1⟩⟩
    have hnot : a ∉ old := fun haold => not_le_of_gt hbefore (Finset.mem_filter.mp haold).2
    have hset : (F.phases (realLayer u)).filter (fun c : ℚ => (c : ℝ) ≤ (a : ℝ)) = insert a old := by
      ext c
      constructor
      · intro hc
        obtain ⟨hc, hca⟩ := Finset.mem_filter.mp hc
        by_cases hcu : (c : ℝ) ≤ u / P
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hc, hcu⟩)
        · have huQ : u < P * (c : ℝ) := by
            have hm := (div_lt_iff₀ hP).mp (lt_of_not_ge hcu)
            nlinarith only [hm]
          have hQD : P * (c : ℝ) ≤ D := by dsimp [P]; nlinarith only [hca, hDa, hP]
          have he := hunique _ ⟨realLayer u, c, hc, rfl⟩ huQ hQD
          have hca' : c = a := Rat.cast_injective (mul_left_cancel₀ (ne_of_gt hP) (he.trans hDa))
          exact Finset.mem_insert.mpr (Or.inl hca')
      · intro hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact Finset.mem_filter.mpr ⟨ha, le_rfl⟩
        · obtain ⟨hc, hcu⟩ := Finset.mem_filter.mp hc
          exact Finset.mem_filter.mpr ⟨hc, hcu.trans hbefore.le⟩
    have hcard : ((F.phases (realLayer u)).filter (fun c : ℚ => (c : ℝ) ≤ (a : ℝ))).card = old.card + 1 := by
      rw [hset, Finset.card_insert_of_notMem hnot]
    unfold nominalColorReal
    rw [← hsame]
    change F.nominalAtReal (realLayer u) (u / P) ≠ F.nominalAtReal (realLayer u) (D / P)
    rw [hphaseD]
    exact nominalAtReal_ne_of_filter_card_succ F _ _ _ hpositive hcard
  · have huTop := (realLayer_bounds hu).2
    have htopD : (2 : ℝ) ^ (realLayer u + 1) ≤ D :=
      (pow_le_pow_right₀ (by norm_num) (by omega)).trans (realLayer_bounds hD1).1
    have hDtop : D = (2 : ℝ) ^ (realLayer u + 1) :=
      (hunique _ ⟨realLayer u + 1, 1, hone _, by simp⟩ huTop htopD).symm
    have hlayer : realLayer D = realLayer u + 1 := by rw [hDtop]; exact realLayer_pow_two _
    have hfull : (F.phases (realLayer u)).filter
        (fun a : ℚ => (a : ℝ) ≤ u / (2 : ℝ) ^ realLayer u) = F.phases (realLayer u) := by
      apply Finset.filter_true_of_mem
      intro a ha
      by_contra h
      have hP : (0 : ℝ) < 2 ^ realLayer u := by positivity
      have huQ : u < (2 : ℝ) ^ realLayer u * (a : ℝ) := by
        have hm := (div_lt_iff₀ hP).mp (lt_of_not_ge h)
        nlinarith only [hm]
      have ha2 : (a : ℝ) < 2 := by exact_mod_cast (hbounds _ a ha).2
      have hQD : (2 : ℝ) ^ realLayer u * (a : ℝ) < D := by
        rw [hDtop, pow_succ]
        nlinarith only [ha2, hP]
      have he := hunique _ ⟨realLayer u, a, ha, rfl⟩ huQ hQD.le
      linarith
    have hfirst : (F.phases (realLayer u + 1)).filter (fun a : ℚ => (a : ℝ) ≤ 1) = {1} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, ha1⟩
        have h1a : (1 : ℝ) ≤ a := by exact_mod_cast (hbounds _ a ha).1
        have he : (a : ℝ) = 1 := le_antisymm ha1 h1a
        exact_mod_cast he
      · intro he
        subst a
        exact ⟨hone _, by norm_num⟩
    have hphaseD : D / (2 : ℝ) ^ realLayer D = 1 := by rw [hlayer, hDtop]; field_simp
    unfold nominalColorReal
    rw [hphaseD, hlayer]
    unfold nominalAtReal
    dsimp only
    rw [hfull, hfirst, Finset.card_singleton]
    have hodd' := hodd (realLayer u)
    split_ifs with hu0 hD0
    · omega
    · simp
    · simp
    · omega

end Erdos197Density.PhaseEvolution

namespace Erdos197Density.PhaseGrid

theorem evolution_nominalColorReal_ne_of_unique_boundary {u D : ℝ}
    (hu : 1 ≤ u) (huD : u < D) (hD : evolution.physicalBoundary D)
    (hunique : ∀ Q : ℝ, evolution.physicalBoundary Q → u < Q → Q ≤ D → Q = D) :
    evolution.nominalColorReal u ≠ evolution.nominalColorReal D := by
  apply evolution.nominalColorReal_ne_of_unique_boundary evolution_one_mem evolution_phase_bounds
    (fun k => by rw [evolution_phases_card]; omega) hu huD hD hunique

end Erdos197Density.PhaseGrid

namespace Erdos197Density.PhaseEvolution

/-- An interval containing exactly one boundary has opposite nominal colors at its two ends. -/
theorem nominalColorReal_ne_of_unique_boundary_in_interval (F : PhaseEvolution)
    (hone : ∀ k, (1 : ℚ) ∈ F.phases k)
    (hbounds : ∀ k a, a ∈ F.phases k → (1 : ℚ) ≤ a ∧ a < 2)
    (hodd : ∀ k, (F.phases k).card % 2 = 1)
    {u v D : ℝ} (hu : 1 ≤ u) (huD : u < D) (hDv : D ≤ v) (hD : F.physicalBoundary D)
    (hunique : ∀ Q : ℝ, F.physicalBoundary Q → u < Q → Q ≤ v → Q = D) :
    F.nominalColorReal u ≠ F.nominalColorReal v := by
  have hflip := nominalColorReal_ne_of_unique_boundary F hone hbounds hodd hu huD hD
    (fun Q hQ huQ hQD => hunique Q hQ huQ (hQD.trans hDv))
  have hsame := nominalColorReal_eq_of_no_boundary F hone (hu.trans huD.le) hDv
    (fun Q hDQ hQv hQ => by have he := hunique Q hQ (huD.trans hDQ) hQv; linarith)
  exact fun he => hflip (he.trans hsame.symm)

end Erdos197Density.PhaseEvolution

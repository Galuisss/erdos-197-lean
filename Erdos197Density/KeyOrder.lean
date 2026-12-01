import Erdos197Density.Basic

namespace Erdos197Density

variable {α : Type*} [LinearOrder α]

/-- The strict predecessors of a point under a key. -/
def keyPredecessors (S : Set ℕ) (key : ℕ → α) (x : ℕ) : Set ℕ :=
  {y ∈ S | key y < key x}

/-- The natural position of a key with finitely many predecessors. -/
noncomputable def keyRank (S : Set ℕ) (key : ℕ → α) (x : ℕ) : ℕ :=
  (keyPredecessors S key x).ncard

theorem keyRank_lt_iff {S : Set ℕ} {key : ℕ → α}
    (hfinite : ∀ x ∈ S, (keyPredecessors S key x).Finite)
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) :
    keyRank S key x < keyRank S key y ↔ key x < key y := by
  have hmono : ∀ a b, a ∈ S → b ∈ S → key a < key b →
      keyRank S key a < keyRank S key b := by
    intro a b ha hb hab
    apply Set.ncard_lt_ncard ?_ (hfinite b hb)
    refine (Set.ssubset_iff_subset_ne).mpr ⟨?_, ?_⟩
    · intro n hn
      exact ⟨hn.1, hn.2.trans hab⟩
    · intro heq
      have ha' : a ∈ keyPredecessors S key b := ⟨ha, hab⟩
      rw [← heq] at ha'
      exact lt_irrefl _ ha'.2
  constructor
  · intro hrank
    by_contra h
    have hyx : key y ≤ key x := le_of_not_gt h
    have hsubset : keyPredecessors S key y ⊆ keyPredecessors S key x :=
      fun _ hn => ⟨hn.1, hn.2.trans_le hyx⟩
    have := Set.ncard_le_ncard hsubset (hfinite x hx)
    exact (not_le_of_gt hrank) this
  · exact hmono x y hx hy

theorem keyRank_injOn {S : Set ℕ} {key : ℕ → α}
    (hinj : Set.InjOn key S)
    (hfinite : ∀ x ∈ S, (keyPredecessors S key x).Finite) :
    Set.InjOn (keyRank S key) S := by
  intro x hx y hy heq
  apply hinj hx hy
  apply le_antisymm
  · by_contra h
    have := (keyRank_lt_iff hfinite hy hx).mpr (lt_of_not_ge h)
    omega
  · by_contra h
    have := (keyRank_lt_iff hfinite hx hy).mpr (lt_of_not_ge h)
    omega

/-- An injective key with finite predecessors and midpoint extrema gives an admissible rank. -/
theorem admissible_keyRank {S : Set ℕ} {key : ℕ → α}
    (hinj : Set.InjOn key S)
    (hfinite : ∀ x ∈ S, (keyPredecessors S key x).Finite)
    (hmid : ∀ x y z, x ∈ S → y ∈ S → z ∈ S → x < y → x + z = 2 * y →
      (key y < key x ↔ key y < key z)) :
    Admissible S (keyRank S key) := by
  refine ⟨keyRank_injOn hinj hfinite, ?_⟩
  intro x y z hx hy hz hxy hap
  rw [keyRank_lt_iff hfinite hy hx, keyRank_lt_iff hfinite hy hz]
  exact hmid x y z hx hy hz hxy hap

/-- Groups occur in increasing index order, followed by their local key order. -/
def groupKey (group : ℕ → ℕ) (localKey : ℕ → α) (n : ℕ) : ℕ ×ₗ α :=
  toLex (group n, localKey n)

omit [LinearOrder α] in
theorem groupKey_injOn {S : Set ℕ} {group : ℕ → ℕ} {localKey : ℕ → α}
    (hinj : ∀ j, Set.InjOn localKey {n ∈ S | group n = j}) :
    Set.InjOn (groupKey group localKey) S := by
  intro x hx y hy hkey
  have hp : (group x, localKey x) = (group y, localKey y) :=
    toLex.injective hkey
  exact hinj (group x) ⟨hx, rfl⟩ ⟨hy, (congrArg Prod.fst hp).symm⟩
    (congrArg Prod.snd hp)

theorem groupKey_finite_predecessors {S : Set ℕ} {group : ℕ → ℕ}
    (localKey : ℕ → α) (hfinite : ∀ j, {n ∈ S | group n = j}.Finite)
    (x : ℕ) : (keyPredecessors S (groupKey group localKey) x).Finite := by
  have hunion : (⋃ j ∈ Set.Iic (group x), {n ∈ S | group n = j}).Finite :=
    (Set.finite_Iic (group x)).biUnion fun j _ => hfinite j
  apply hunion.subset
  intro n hn
  have hle : group n ≤ group x := by
    have h := Prod.Lex.lt_iff.mp hn.2
    exact h.elim (fun h => h.le) (fun h => h.1.le)
  exact Set.mem_iUnion.mpr ⟨group n,
    Set.mem_iUnion.mpr ⟨hle, hn.1, rfl⟩⟩

/-- The two progression configurations needed for finite-group concatenation. -/
theorem grouped_admissible {S : Set ℕ} {group : ℕ → ℕ} {localKey : ℕ → α}
    (hinj : ∀ j, Set.InjOn localKey {n ∈ S | group n = j})
    (hfinite : ∀ j, {n ∈ S | group n = j}.Finite)
    (htriple : ∀ x y z, x ∈ S → y ∈ S → z ∈ S → x < y → x + z = 2 * y →
      (group x = group y ∧ group y = group z ∧
        (localKey y < localKey x ↔ localKey y < localKey z)) ∨
      (group x < group y ∧ group y = group z ∧ localKey z < localKey y)) :
    Admissible S (keyRank S (groupKey group localKey)) := by
  apply admissible_keyRank (groupKey_injOn hinj)
    (fun x _ => groupKey_finite_predecessors localKey hfinite x)
  intro x y z hx hy hz hxy hap
  simp only [groupKey, Prod.Lex.lt_iff]
  rcases htriple x y z hx hy hz hxy hap with ⟨hxyg, hyzg, hmid⟩ |
    ⟨hxyg, hyzg, hzy⟩
  · simpa [hxyg, hyzg] using hmid
  · constructor
    · rintro (hlt | ⟨heq, _⟩)
      · exact (not_lt_of_ge hxyg.le hlt).elim
      · exact (ne_of_gt hxyg heq).elim
    · rintro (hlt | ⟨_, hlt⟩)
      · exact (lt_irrefl _ (hyzg ▸ hlt)).elim
      · exact (not_lt_of_gt hzy hlt).elim

/-- Within a special group, larger boundary centres occur first. -/
def reverseCenterKey (center : ℕ → ℕ) (address : ℕ → α) (n : ℕ) : ℕᵒᵈ ×ₗ α :=
  toLex (OrderDual.toDual (center n), address n)

theorem reverseCenterKey_lt_of_center_lt (center : ℕ → ℕ) (address : ℕ → α)
    {x y : ℕ} (hxy : center x < center y) :
    reverseCenterKey center address y < reverseCenterKey center address x := by
  exact Prod.Lex.lt_iff.mpr (Or.inl hxy)

theorem reverseCenterKey_lt_same_center (center : ℕ → ℕ) (address : ℕ → α)
    {x y : ℕ} (hxy : center x = center y) :
    reverseCenterKey center address x < reverseCenterKey center address y ↔
      address x < address y := by
  simp [reverseCenterKey, Prod.Lex.lt_iff, hxy]

end Erdos197Density

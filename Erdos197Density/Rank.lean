import Erdos197Density.Basic

namespace Erdos197Density

variable {S T : Set ℕ} {rank : ℕ → ℕ}

theorem Admissible.mono (h : Admissible S rank) (hTS : T ⊆ S) :
    Admissible T rank :=
  ⟨h.inj.mono hTS, fun x y z hx hy hz => h.mid x y z (hTS hx) (hTS hy) (hTS hz)⟩

theorem Permutable.mono (h : Permutable S) (hTS : T ⊆ S) : Permutable T :=
  ⟨hTS.trans h.1, h.2.imp fun _ hr => hr.mono hTS⟩

theorem Admissible.affine (h : Admissible S rank) (a d : ℕ) (hd : 0 < d) :
    Admissible ((fun n => a + d * n) ⁻¹' S) (fun n => rank (a + d * n)) := by
  constructor
  · intro x hx y hy he
    have he' := h.inj hx hy he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he')
  · intro x y z hx hy hz hxy hap
    apply h.mid _ _ _ hx hy hz
    · exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hxy hd) a
    · nlinarith only [hap]

theorem Admissible.restrict_rankPrefix (h : Admissible S rank) (cut : ℕ) :
    Admissible (rankPrefix S rank cut) rank :=
  h.mono fun _ hn => hn.1

theorem Admissible.rankPrefix_finite (h : Admissible S rank) (cut : ℕ) :
    (rankPrefix S rank cut).Finite := by
  apply Set.Finite.of_injOn (t := Set.Iio cut) (f := rank)
  · exact fun _ hn => hn.2
  · exact h.inj.mono fun _ hn => hn.1
  · exact Set.finite_Iio cut

/-- Reflecting a point about a later midpoint puts the reflection before the midpoint. -/
theorem Admissible.reflection_before (h : Admissible S rank)
    {x y z : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x < y) (hap : x + z = 2 * y) (hanchor : rank x < rank y) :
    rank z < rank y := by
  have hm := h.mid x y z hx hy hz hxy hap
  have hne : rank z ≠ rank y := fun he => by
    have := h.inj hz hy he
    omega
  omega

theorem Admissible.reflection_prefix (h : Admissible S rank)
    {x y z cut : ℕ} (hx : x ∈ S) (hy : y ∈ rankPrefix S rank cut) (hz : z ∈ S)
    (hxy : x < y) (hap : x + z = 2 * y) (hanchor : rank x < rank y) :
    z ∈ rankPrefix S rank cut :=
  ⟨hz, (h.reflection_before hx hy.1 hz hxy hap hanchor).trans hy.2⟩

theorem Admissible.avoids_of_rank_strictMono {ι : Type*} [LinearOrder ι]
    (h : Admissible S rank) (f : ι → ℕ) (hf : ∀ i, f i ∈ S)
    (hm : StrictMono (rank ∘ f)) : AvoidsMonotoneAP f := by
  intro i j k hij hjk hap
  have hij' : rank (f i) < rank (f j) := hm hij
  have hjk' : rank (f j) < rank (f k) := hm hjk
  rcases hap with ⟨hijv, _, he⟩ | ⟨hkjv, _, he⟩
  · have := h.mid _ _ _ (hf i) (hf j) (hf k) hijv he
    omega
  · have := h.mid _ _ _ (hf k) (hf j) (hf i) hkjv (by omega)
    omega

/-- Any increasing encoding of the positions of an admissible listing gives natural ranks. -/
theorem admissible_of_enum {ι : Type*} [LinearOrder ι]
    (f : ι ≃ S) (position : ι → ℕ) (hposition : StrictMono position)
    (hf : AvoidsMonotoneAP (fun i => (f i : ℕ))) :
    ∃ rank : ℕ → ℕ, Admissible S rank := by
  classical
  let rank : ℕ → ℕ := fun x => if hx : x ∈ S then position (f.symm ⟨x, hx⟩) else 0
  have hr : ∀ x (hx : x ∈ S), rank x = position (f.symm ⟨x, hx⟩) :=
    fun x hx => dite_eq_left hx
  refine ⟨rank, ?_, ?_⟩
  · intro x hx y hy he
    rw [hr x hx, hr y hy] at he
    exact congrArg Subtype.val (f.symm.injective (hposition.injective he))
  · intro x y z hx hy hz hxy hap
    have hxz : y < z := by omega
    have hne₁ : rank y ≠ rank x := by
      rw [hr y hy, hr x hx]
      intro he
      have he' : y = x := congrArg Subtype.val (f.symm.injective (hposition.injective he))
      omega
    have hne₂ : rank y ≠ rank z := by
      rw [hr y hy, hr z hz]
      intro he
      have he' : y = z := congrArg Subtype.val (f.symm.injective (hposition.injective he))
      omega
    have hforward : ¬ (rank x < rank y ∧ rank y < rank z) := by
      rintro ⟨h₁, h₂⟩
      rw [hr x hx, hr y hy] at h₁
      rw [hr y hy, hr z hz] at h₂
      have hbad := hf (f.symm ⟨x, hx⟩) (f.symm ⟨y, hy⟩) (f.symm ⟨z, hz⟩)
        (hposition.lt_iff_lt.mp h₁) (hposition.lt_iff_lt.mp h₂)
      apply hbad
      exact Or.inl (by simpa using And.intro hxy (And.intro hxz hap))
    have hbackward : ¬ (rank z < rank y ∧ rank y < rank x) := by
      rintro ⟨h₁, h₂⟩
      rw [hr z hz, hr y hy] at h₁
      rw [hr y hy, hr x hx] at h₂
      have hbad := hf (f.symm ⟨z, hz⟩) (f.symm ⟨y, hy⟩) (f.symm ⟨x, hx⟩)
        (hposition.lt_iff_lt.mp h₁) (hposition.lt_iff_lt.mp h₂)
      apply hbad
      exact Or.inr (by simpa [Nat.add_comm] using And.intro hxy (And.intro hxz hap))
    omega

end Erdos197Density

namespace Erdos197Density

variable {S : Set ℕ} {rank : ℕ → ℕ}

/-- An infinite admissible rank can be compressed to an enumeration with no gaps. -/
theorem Admissible.infinite_enum (h : Admissible S rank) (hS : S.Infinite) :
    ∃ f : ℕ ≃ S, AvoidsMonotoneAP (fun i => (f i : ℕ)) := by
  classical
  let r : S → ℕ := fun x => rank x
  have hr : Function.Injective r := fun x y he => Subtype.ext (h.inj x.2 y.2 he)
  let e : S ≃ Set.range r := Equiv.ofInjective r hr
  let : Infinite S := hS.to_subtype
  let : Infinite (Set.range r) := Infinite.of_injective e e.injective
  let o := Nat.Subtype.orderIsoOfNat (Set.range r)
  let f : ℕ ≃ S := o.toEquiv.trans e.symm
  have hf : ∀ i, rank (f i) = (o i : ℕ) := by
    intro i
    change (e (e.symm (o i)) : ℕ) = (o i : ℕ)
    exact congrArg Subtype.val (e.apply_symm_apply (o i))
  refine ⟨f, h.avoids_of_rank_strictMono (fun i => (f i : ℕ)) (fun i => (f i).2) ?_⟩
  intro i j hij
  change rank (f i) < rank (f j)
  rw [hf i, hf j]
  exact o.strictMono hij

/-- A finite admissible rank gives a finite permutation, including the empty set. -/
theorem Admissible.finite_enum (h : Admissible S rank) (hS : S.Finite) :
    ∃ n : ℕ, ∃ f : Fin n ≃ S, AvoidsMonotoneAP (fun i => (f i : ℕ)) := by
  classical
  let r : S → ℕ := fun x => rank x
  have hr : Function.Injective r := fun x y he => Subtype.ext (h.inj x.2 y.2 he)
  let e : S ≃ Set.range r := Equiv.ofInjective r hr
  let : Fintype S := hS.fintype
  let : Fintype (Set.range r) := Fintype.ofEquiv S e
  let o := Fintype.orderIsoFinOfCardEq (Set.range r) (Fintype.card_congr e.symm)
  let f : Fin (Fintype.card S) ≃ S := o.toEquiv.trans e.symm
  have hf : ∀ i, rank (f i) = (o i : ℕ) := by
    intro i
    change (e (e.symm (o i)) : ℕ) = (o i : ℕ)
    exact congrArg Subtype.val (e.apply_symm_apply (o i))
  refine ⟨Fintype.card S, f,
    h.avoids_of_rank_strictMono (fun i => (f i : ℕ)) (fun i => (f i).2) ?_⟩
  intro i j hij
  change rank (f i) < rank (f j)
  rw [hf i, hf j]
  exact o.strictMono hij

theorem admissible_iff_infinite_enum (hS : S.Infinite) :
    (∃ rank : ℕ → ℕ, Admissible S rank) ↔
      ∃ f : ℕ ≃ S, AvoidsMonotoneAP (fun i => (f i : ℕ)) := by
  constructor
  · rintro ⟨rank, hrank⟩
    exact hrank.infinite_enum hS
  · rintro ⟨f, hf⟩
    exact admissible_of_enum f id (fun _ _ hij => hij) hf

theorem admissible_iff_finite_enum (hS : S.Finite) :
    (∃ rank : ℕ → ℕ, Admissible S rank) ↔
      ∃ n : ℕ, ∃ f : Fin n ≃ S, AvoidsMonotoneAP (fun i => (f i : ℕ)) := by
  constructor
  · rintro ⟨rank, hrank⟩
    exact hrank.finite_enum hS
  · rintro ⟨n, f, hf⟩
    exact admissible_of_enum f Fin.val (fun _ _ hij => hij) hf

theorem permutable_iff_infinite_enum (hS : S.Infinite) :
    Permutable S ↔ S ⊆ Positives ∧
      ∃ f : ℕ ≃ S, AvoidsMonotoneAP (fun i => (f i : ℕ)) := by
  exact and_congr_right fun _ => admissible_iff_infinite_enum hS

theorem permutable_iff_finite_enum (hS : S.Finite) :
    Permutable S ↔ S ⊆ Positives ∧
      ∃ n : ℕ, ∃ f : Fin n ≃ S, AvoidsMonotoneAP (fun i => (f i : ℕ)) := by
  exact and_congr_right fun _ => admissible_iff_finite_enum hS

end Erdos197Density

import Erdos197Density.Rows.Bounds

/-! Exact splitting of row scores and hole budgets into arithmetic residue classes. -/

namespace Erdos197Density.Rows

open scoped BigOperators

def residueLength (length modulus residue : ℕ) : ℕ :=
  (length + modulus - 1 - residue) / modulus

theorem residueLength_lt_iff (length modulus residue index : ℕ)
    (hmodulus : 0 < modulus) (hresidue : residue < modulus) :
    index < residueLength length modulus residue ↔ residue + modulus * index < length := by
  have hsub : length + modulus - 1 - residue + residue = length + modulus - 1 :=
    Nat.sub_add_cancel (by omega)
  have hdiv := Nat.div_add_mod (length + modulus - 1 - residue) modulus
  have hrem := Nat.mod_lt (length + modulus - 1 - residue) hmodulus
  unfold residueLength
  constructor
  · intro hi
    have hmul := Nat.mul_le_mul_left modulus (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at hmul
    omega
  · intro hi
    by_contra hn
    have hmul := Nat.mul_le_mul_left modulus (Nat.le_of_not_gt hn)
    omega

theorem sum_range_residues {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (length modulus : ℕ) (hmodulus : 0 < modulus) :
    (∑ i ∈ Finset.range length, f i) =
      ∑ residue ∈ Finset.range modulus, ∑ index ∈ Finset.range (residueLength length modulus residue),
        f (residue + modulus * index) := by
  rw [Finset.sum_sigma']
  apply Finset.sum_bij (fun i _ => (⟨i % modulus, i / modulus⟩ : Σ _ : ℕ, ℕ))
  · intro i hi
    simp only [Finset.mem_sigma, Finset.mem_range]
    refine ⟨Nat.mod_lt i hmodulus, ?_⟩
    apply (residueLength_lt_iff length modulus (i % modulus) (i / modulus)
      hmodulus (Nat.mod_lt i hmodulus)).mpr
    rw [Nat.mod_add_div]
    exact Finset.mem_range.mp hi
  · intro i hi j hj he
    have hmod := congrArg (fun p : Σ _ : ℕ, ℕ => p.1) he
    have hdiv := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he
    change i % modulus = j % modulus at hmod
    change i / modulus = j / modulus at hdiv
    calc
      i = i % modulus + modulus * (i / modulus) := (Nat.mod_add_div i modulus).symm
      _ = j % modulus + modulus * (j / modulus) := by rw [hmod, hdiv]
      _ = j := Nat.mod_add_div j modulus
  · intro pair hpair
    obtain ⟨hr, hi⟩ := Finset.mem_sigma.mp hpair
    have hr' := Finset.mem_range.mp hr
    have hi' := Finset.mem_range.mp hi
    refine ⟨pair.1 + modulus * pair.2, ?_, ?_⟩
    · exact Finset.mem_range.mpr ((residueLength_lt_iff length modulus pair.1 pair.2 hmodulus hr').mp hi')
    · apply Sigma.ext
      · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr']
      · apply heq_of_eq
        simp [Nat.add_mul_div_left _ _ hmodulus, Nat.div_eq_of_lt hr']
  · intro i hi
    rw [Nat.mod_add_div]

theorem residueLength_sum (length modulus : ℕ) (hmodulus : 0 < modulus) :
    (∑ residue ∈ Finset.range modulus, residueLength length modulus residue) = length := by
  simpa using (sum_range_residues (fun _ => (1 : ℕ)) length modulus hmodulus).symm

theorem residueLength_eq (length modulus residue : ℕ)
    (hmodulus : 0 < modulus) (hresidue : residue < modulus) :
    residueLength length modulus residue = length / modulus + if residue < length % modulus then 1 else 0 := by
  have hdiv := Nat.div_add_mod length modulus
  have hrem := Nat.mod_lt length hmodulus
  have hlower : length / modulus ≤ residueLength length modulus residue := by
    by_contra hn
    have hlt : residueLength length modulus residue < length / modulus := by omega
    have hmul := Nat.mul_le_mul_left modulus (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at hmul
    have hnot : ¬ residue + modulus * residueLength length modulus residue < length := by
      rw [← residueLength_lt_iff _ _ _ _ hmodulus hresidue]
      omega
    omega
  have hupper : residueLength length modulus residue ≤ length / modulus + 1 := by
    by_contra hn
    have hlt : length / modulus + 1 < residueLength length modulus residue := by omega
    have hpoint := (residueLength_lt_iff _ _ _ _ hmodulus hresidue).mp hlt
    rw [Nat.mul_add, Nat.mul_one] at hpoint
    omega
  have hcut : length / modulus < residueLength length modulus residue ↔ residue < length % modulus := by
    rw [residueLength_lt_iff _ _ _ _ hmodulus hresidue]
    omega
  split_ifs <;> omega

theorem sum_residueLength_values {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (length modulus : ℕ) (hmodulus : 0 < modulus) :
    (∑ residue ∈ Finset.range modulus, f (residueLength length modulus residue)) =
      (modulus - length % modulus) • f (length / modulus) +
        (length % modulus) • f (length / modulus + 1) := by
  have hrem := Nat.mod_lt length hmodulus
  have he : modulus = length % modulus + (modulus - length % modulus) := by omega
  have hsplit := Finset.sum_range_add (fun residue => f (residueLength length modulus residue))
    (length % modulus) (modulus - length % modulus)
  rw [← he] at hsplit
  have hlong : (∑ residue ∈ Finset.range (length % modulus), f (residueLength length modulus residue)) =
      (length % modulus) • f (length / modulus + 1) := by
    calc
      _ = ∑ _residue ∈ Finset.range (length % modulus), f (length / modulus + 1) := by
        apply Finset.sum_congr rfl
        intro residue hr
        have hr' := Finset.mem_range.mp hr
        rw [residueLength_eq length modulus residue hmodulus (by omega)]
        simp only [ite_eq_left hr']
      _ = _ := by simp
  have hshort : (∑ index ∈ Finset.range (modulus - length % modulus),
      f (residueLength length modulus (length % modulus + index))) =
        (modulus - length % modulus) • f (length / modulus) := by
    calc
      _ = ∑ _index ∈ Finset.range (modulus - length % modulus), f (length / modulus) := by
        apply Finset.sum_congr rfl
        intro index hi
        have hi' := Finset.mem_range.mp hi
        rw [residueLength_eq length modulus (length % modulus + index) hmodulus (by omega)]
        simp only [show ¬ length % modulus + index < length % modulus by omega, ↓reduceIte, add_zero]
      _ = _ := by simp
  rw [hlong, hshort] at hsplit
  simpa only [add_comm] using hsplit

theorem residueLength_sub_mul (length modulus residue gap : ℕ)
    (hmodulus : 0 < modulus) (hresidue : residue < modulus) :
    residueLength (length - modulus * gap) modulus residue = residueLength length modulus residue - gap := by
  have hiff (index : ℕ) :
      index < residueLength (length - modulus * gap) modulus residue ↔
        index < residueLength length modulus residue - gap := by
    have hshift : index < residueLength length modulus residue - gap ↔
        index + gap < residueLength length modulus residue := by omega
    rw [residueLength_lt_iff _ _ _ _ hmodulus hresidue, hshift,
      residueLength_lt_iff _ _ _ _ hmodulus hresidue]
    simp only [Nat.mul_add]
    omega
  have h₀ := hiff (residueLength (length - modulus * gap) modulus residue)
  have h₁ := hiff (residueLength length modulus residue - gap)
  omega

theorem indexScore_residues (w : ℕ → Option Bool) (length modulus gap : ℕ) (hmodulus : 0 < modulus) :
    indexScore w length (modulus * gap) =
      ∑ residue ∈ Finset.range modulus,
        indexScore (fun i => w (residue + modulus * i)) (residueLength length modulus residue) gap := by
  unfold indexScore
  rw [sum_range_residues _ _ modulus hmodulus]
  apply Finset.sum_congr rfl
  intro residue hresidue
  rw [residueLength_sub_mul length modulus residue gap hmodulus (Finset.mem_range.mp hresidue)]
  apply Finset.sum_congr rfl
  intro index _
  simp only [Nat.mul_add, Nat.add_assoc]

theorem indexIntegerScore_residues (kind : ScoreKind) (w : ℕ → Option Bool)
    (length modulus gap : ℕ) (hmodulus : 0 < modulus) :
    indexIntegerScore kind w length (modulus * gap) =
      ∑ residue ∈ Finset.range modulus,
        indexIntegerScore kind (fun i => w (residue + modulus * i))
          (residueLength length modulus residue) gap := by
  cases kind
  · exact indexScore_residues w length modulus gap hmodulus
  · simp only [indexIntegerScore, indexJointScore]
    rw [show 2 * (modulus * gap) = modulus * (2 * gap) by ring,
      indexScore_residues w length modulus gap hmodulus,
      indexScore_residues w length modulus (2 * gap) hmodulus,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem indexHoleCount_residues (w : ℕ → Option Bool) (length modulus : ℕ) (hmodulus : 0 < modulus) :
    indexHoleCount w length = ∑ residue ∈ Finset.range modulus,
      indexHoleCount (fun i => w (residue + modulus * i)) (residueLength length modulus residue) := by
  exact sum_range_residues (fun i => if w i = none then (1 : ℕ) else 0) length modulus hmodulus

theorem RealizableRow.residue {length : ℕ} {w : ℕ → Option Bool} (hw : RealizableRow length w)
    (modulus residue : ℕ) (hmodulus : 0 < modulus) (hresidue : residue < modulus) :
    RealizableRow (residueLength length modulus residue) (fun i => w (residue + modulus * i)) :=
  hw.affine residue modulus _ hmodulus (fun i hi =>
    (residueLength_lt_iff length modulus residue i hmodulus hresidue).mp hi)

theorem residue_score_bound {kind : ScoreKind} {w : ℕ → Option Bool} {length modulus gap : ℕ}
    (hmodulus : 0 < modulus) (hw : RealizableRow length w) (upper : ℕ → ℕ)
    (hupper : ∀ residue, residue < modulus → BoundForRows kind gap
      (residueLength length modulus residue)
      (indexHoleCount (fun i => w (residue + modulus * i)) (residueLength length modulus residue)) (upper residue)) :
    indexIntegerScore kind w length (modulus * gap) ≤ ∑ residue ∈ Finset.range modulus, upper residue := by
  rw [indexIntegerScore_residues kind w length modulus gap hmodulus]
  apply Finset.sum_le_sum
  intro residue hresidue
  have hr := Finset.mem_range.mp hresidue
  exact hupper residue hr _ (hw.residue modulus residue hmodulus hr) rfl

end Erdos197Density.Rows

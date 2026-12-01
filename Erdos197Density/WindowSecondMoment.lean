import Erdos197Density.Window

/-! Finite second moments for parity samples. -/

namespace Erdos197Density

open Filter
open scoped Topology
open Classical

private theorem centered_sum_identity {Ω ι : Type*} (T : Finset Ω) (I : Finset ι)
    (f : Ω → ι → ℝ) (c : ℝ) :
    (∑ x ∈ T, ((∑ i ∈ I, f x i) - c) ^ 2) =
      (∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ T, f x i * f x j) -
        2 * c * (∑ i ∈ I, ∑ x ∈ T, f x i) + T.card * c ^ 2 := by
  have hpoint : ∀ x, ((∑ i ∈ I, f x i) - c) ^ 2 =
      (∑ i ∈ I, ∑ j ∈ I, f x i * f x j) - 2 * c * (∑ i ∈ I, f x i) + c ^ 2 := by
    intro x
    rw [← Finset.sum_mul_sum]
    ring
  have hquad : (∑ x ∈ T, ∑ i ∈ I, ∑ j ∈ I, f x i * f x j) =
      ∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ T, f x i * f x j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
  have hlinear : (∑ x ∈ T, ∑ i ∈ I, f x i) = ∑ i ∈ I, ∑ x ∈ T, f x i := Finset.sum_comm
  have hmul : (∑ x ∈ T, 2 * c * (∑ i ∈ I, f x i)) = 2 * c * (∑ x ∈ T, ∑ i ∈ I, f x i) :=
    (Finset.mul_sum _ _ _).symm
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hquad, hmul, hlinear,
    Finset.sum_const, nsmul_eq_mul]

theorem sample_second_moment_limit {Ω ι : Type*} [Fintype ι]
    (T : ℕ → Finset Ω) (f : ℕ → Ω → ι → ℝ) (N : ℕ → ℝ) (mass : ℝ)
    (hmass : Tendsto (fun n => ((T n).card : ℝ) / (N n) ^ 2) atTop (nhds mass))
    (hsingle : ∀ i, Tendsto (fun n => (∑ x ∈ T n, f n x i) / (N n) ^ 2)
      atTop (nhds (mass / 2)))
    (hpair : ∀ i j, Tendsto (fun n => (∑ x ∈ T n, f n x i * f n x j) / (N n) ^ 2)
      atTop (nhds (if i = j then mass / 2 else mass / 4))) :
    Tendsto (fun n => (∑ x ∈ T n, ((∑ i, f n x i) - (Fintype.card ι : ℝ) / 2) ^ 2) /
      (N n) ^ 2) atTop (nhds ((Fintype.card ι : ℝ) * mass / 4)) := by
  classical
  let m : ℝ := Fintype.card ι
  let c := m / 2
  have hquad := tendsto_finsetSum Finset.univ
    (fun (i : ι) _ => tendsto_finsetSum Finset.univ (fun (j : ι) _ => hpair i j))
  have hlinear := tendsto_finsetSum Finset.univ (fun (i : ι) _ => hsingle i)
  have hlim := (hquad.sub (hlinear.const_mul (2 * c))).add (hmass.mul_const (c ^ 2))
  have heq : ∀ n, (∑ x ∈ T n, ((∑ i, f n x i) - c) ^ 2) / (N n) ^ 2 =
      (∑ i, ∑ j, (∑ x ∈ T n, f n x i * f n x j) / (N n) ^ 2) -
        2 * c * (∑ i, (∑ x ∈ T n, f n x i) / (N n) ^ 2) +
          (((T n).card : ℝ) / (N n) ^ 2) * c ^ 2 := by
    intro n
    rw [centered_sum_identity]
    simp_rw [← Finset.sum_div]
    ring
  have hrow : ∀ i : ι, (∑ j : ι, if i = j then mass / 2 else mass / 4) = (m + 1) * mass / 4 := by
    intro i
    have hpoint : ∀ j : ι, (if i = j then mass / 2 else mass / 4) =
        mass / 4 + if i = j then mass / 4 else 0 := by
      intro j
      by_cases hij : i = j <;> simp only [hij, ite_true, ite_false] <;> ring
    simp_rw [hpoint]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    dsimp [m]
    ring
  have htarget : (∑ i : ι, ∑ j : ι, if i = j then mass / 2 else mass / 4) -
      2 * c * (∑ _i : ι, mass / 2) + mass * c ^ 2 = m * mass / 4 := by
    simp_rw [hrow]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [c, m]
    ring
  simpa only [← heq, htarget] using hlim

theorem interior_parity_sum_second_moment {S : Set ℕ} {rank : ℕ → ℕ}
    (h : Admissible S rank) (hfull : Set.Icc 0 300 ⊆ S) (cut : ℕ) (g : ℕ → ℝ)
    (hg : ∀ j, j ≤ 300 → g j = if rank j < cut then 1 else 0) :
    (25 : ℝ) ^ 2 ≤ ((∑ i : Fin 50, g (100 + 2 * i)) - 25) ^ 2 +
      ((∑ i : Fin 50, g (101 + 2 * i)) - 25) ^ 2 := by
  have hbound := interior_prefix_parity h (L := 100) (by omega) hfull cut
  rcases hbound with hefull | hofull | heempty | hoempty
  · have hv : ∀ i : Fin 50, g (100 + 2 * i) = 1 := by
      intro i
      have hi := i.isLt
      have hr := hefull (100 + 2 * i) ⟨by omega, by omega⟩ ⟨50 + i, by omega⟩
      simp only [hg (100 + 2 * i) (by omega), hr, ite_true]
    have hs : (∑ i : Fin 50, g (100 + 2 * i)) = 50 := by simp_rw [hv]; norm_num
    rw [hs]
    norm_num only [show (50 : ℝ) - 25 = 25 by norm_num]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · have hv : ∀ i : Fin 50, g (101 + 2 * i) = 1 := by
      intro i
      have hi := i.isLt
      have hr := hofull (101 + 2 * i) ⟨by omega, by omega⟩ ⟨50 + i, by omega⟩
      simp only [hg (101 + 2 * i) (by omega), hr, ite_true]
    have hs : (∑ i : Fin 50, g (101 + 2 * i)) = 50 := by simp_rw [hv]; norm_num
    rw [hs]
    norm_num only [show (50 : ℝ) - 25 = 25 by norm_num]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · have hv : ∀ i : Fin 50, g (100 + 2 * i) = 0 := by
      intro i
      have hi := i.isLt
      have hr := heempty (100 + 2 * i) ⟨by omega, by omega⟩ ⟨50 + i, by omega⟩
      simp only [hg (100 + 2 * i) (by omega), show ¬ rank (100 + 2 * i) < cut by omega, ite_false]
    have hs : (∑ i : Fin 50, g (100 + 2 * i)) = 0 := by simp_rw [hv]; simp
    rw [hs]
    simp only [zero_sub, neg_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · have hv : ∀ i : Fin 50, g (101 + 2 * i) = 0 := by
      intro i
      have hi := i.isLt
      have hr := hoempty (101 + 2 * i) ⟨by omega, by omega⟩ ⟨50 + i, by omega⟩
      simp only [hg (101 + 2 * i) (by omega), show ¬ rank (101 + 2 * i) < cut by omega, ite_false]
    have hs : (∑ i : Fin 50, g (101 + 2 * i)) = 0 := by simp_rw [hv]; simp
    rw [hs]
    simp only [zero_sub, neg_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)

end Erdos197Density

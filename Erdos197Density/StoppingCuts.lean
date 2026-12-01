import Erdos197Density.Rank

namespace Erdos197Density

noncomputable section
open Classical

/-- An injective rank adds at most one member of a finite set at each cut. -/
theorem rank_filter_card_succ_le {F : Finset ℕ} {rank : ℕ → ℕ}
    (hrank : Set.InjOn rank (F : Set ℕ)) (cut : ℕ) :
    (F.filter (fun n => rank n < cut + 1)).card ≤
      (F.filter (fun n => rank n < cut)).card + 1 := by
  let A := F.filter (fun n => rank n < cut + 1)
  let B := F.filter (fun n => rank n < cut)
  have hsmall : (A \ B).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hxA := Finset.mem_sdiff.mp hx
    have hyA := Finset.mem_sdiff.mp hy
    have hxF := (Finset.mem_filter.mp hxA.1).1
    have hyF := (Finset.mem_filter.mp hyA.1).1
    have hxcut : rank x = cut := by
      have hxc := (Finset.mem_filter.mp hxA.1).2
      have hxl : ¬ rank x < cut := fun hh => hxA.2 (Finset.mem_filter.mpr ⟨hxF, hh⟩)
      omega
    have hycut : rank y = cut := by
      have hyc := (Finset.mem_filter.mp hyA.1).2
      have hyl : ¬ rank y < cut := fun hh => hyA.2 (Finset.mem_filter.mpr ⟨hyF, hh⟩)
      omega
    exact hrank hxF hyF (hxcut.trans hycut.symm)
  have hh := Finset.card_le_card_sdiff_add_card (s := A) (t := B)
  change A.card ≤ B.card + 1
  omega

/-- A finite family reaches its first positive threshold with no overshoot. -/
theorem exists_first_rank_cut {ι : Type*} [Fintype ι]
    (F : ι → Finset ℕ) (rank : ℕ → ℕ)
    (hrank : ∀ i, Set.InjOn rank (F i : Set ℕ)) (threshold : ι → ℕ)
    (hpositive : ∀ i, 0 < threshold i)
    (hattainable : ∃ i, threshold i ≤ (F i).card) :
    ∃ cut : ℕ, 0 < cut ∧
      (∀ c < cut, ∀ i, ((F i).filter (fun n => rank n < c)).card < threshold i) ∧
      (∀ i, ((F i).filter (fun n => rank n < cut)).card ≤ threshold i) ∧
      ∃ i, ((F i).filter (fun n => rank n < cut)).card = threshold i := by
  let cuts : Set ℕ := {c | ∃ i, threshold i ≤ ((F i).filter (fun n => rank n < c)).card}
  have hcuts : cuts.Nonempty := by
    obtain ⟨i, hi⟩ := hattainable
    refine ⟨(F i).sup rank + 1, i, ?_⟩
    have hfull : (F i).filter (fun n => rank n < (F i).sup rank + 1) = F i := by
      apply Finset.filter_eq_self.mpr
      intro n hn
      exact Nat.lt_succ_of_le (Finset.le_sup hn)
    simpa only [hfull] using hi
  let cut := sInf cuts
  have hcut : cut ∈ cuts := Nat.sInf_mem hcuts
  have hprior : ∀ c < cut, ∀ i, ((F i).filter (fun n => rank n < c)).card < threshold i := by
    intro c hc i
    by_contra h
    have hmem : c ∈ cuts := ⟨i, le_of_not_gt h⟩
    have hmin : cut ≤ c := Nat.sInf_le hmem
    omega
  have hcutpos : 0 < cut := by
    by_contra hz
    have hzero : cut = 0 := by omega
    obtain ⟨i, hi⟩ := hcut
    simp [hzero] at hi
    have := hpositive i
    omega
  have hupper : ∀ i, ((F i).filter (fun n => rank n < cut)).card ≤ threshold i := by
    intro i
    have hp := hprior (cut - 1) (by omega) i
    have hs := rank_filter_card_succ_le (hrank i) (cut - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ cut)] at hs
    omega
  obtain ⟨i, hi⟩ := hcut
  exact ⟨cut, hcutpos, hprior, hupper, i, le_antisymm (hupper i) hi⟩

end
end Erdos197Density

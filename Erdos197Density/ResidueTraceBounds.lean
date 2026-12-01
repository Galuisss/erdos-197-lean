import Erdos197Density.ExtremalWindows

namespace Erdos197Density

open Filter
open scoped Topology
noncomputable section
open Classical

/-- Indexing a residue class loses only the two endpoint inequalities. -/
theorem intervalResidueCount_le_trace {S : Set ℕ} {q r N M : ℕ}
    (hq : 0 < q) (hr : r < q) (hN : q ≤ N) :
    intervalResidueCount S N M q r ≤ intervalCount (ResidueTrace S q r) (N / q) (M / q) := by
  unfold intervalResidueCount intervalCount
  apply Finset.card_le_card_of_injOn (fun n => n / q)
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hn
    obtain ⟨⟨hnlo, hnhi⟩, hS, hmod⟩ := hn
    have hnN : N ≤ n := (le_max_right 1 N).trans hnlo
    have hidxpos : 1 ≤ n / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hnrep : q * (n / q) + r = n := by
      have hh := Nat.div_add_mod n q
      rw [hmod, Nat.mod_eq_of_lt hr] at hh
      exact hh
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨max_le hidxpos (Nat.div_le_div_right hnN), Nat.div_le_div_right hnhi⟩, ?_⟩
    exact ⟨hidxpos, by simpa only [hnrep] using hS⟩
  · intro n hn m hm heq
    simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq] at hn hm
    have hnmod := hn.2.2
    have hmmod := hm.2.2
    dsimp only at heq
    have hnrep := Nat.div_add_mod n q
    have hmrep := Nat.div_add_mod m q
    rw [hnmod, Nat.mod_eq_of_lt hr] at hnrep
    rw [hmmod, Nat.mod_eq_of_lt hr, ← heq] at hmrep
    omega

/-- At most one positive representative lies before the first positive trace index. -/
theorem residueCount_le_trace_count_add_one {S : Set ℕ} {q r X : ℕ}
    (hq : 0 < q) (hr : r < q) :
    residueCount S X q r ≤ count (ResidueTrace S q r) (X / q) + 1 := by
  let F := (Finset.Icc 1 X).filter (fun n => n ∈ S ∧ n % q = r % q)
  let G := (Finset.Icc (max 1 q) X).filter (fun n => n ∈ S ∧ n % q = r % q)
  have hsmall : F \ G ⊆ {r} := by
    intro n hn
    obtain ⟨hnF, hnG⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hIn, hS, hmod⟩ := Finset.mem_filter.mp hnF
    have hnq : n < q := by
      by_contra h
      apply hnG
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨max_le (Finset.mem_Icc.mp hIn).1 (le_of_not_gt h), (Finset.mem_Icc.mp hIn).2⟩, hS, hmod⟩
    apply Finset.mem_singleton.mpr
    simpa only [Nat.mod_eq_of_lt hnq, Nat.mod_eq_of_lt hr] using hmod
  have hcard : F.card ≤ G.card + 1 := by
    have hh := Finset.card_le_card_sdiff_add_card (s := F) (t := G)
    have hs := Finset.card_le_card hsmall
    simp only [Finset.card_singleton] at hs
    omega
  have htrace := intervalResidueCount_le_trace (S := S) (N := q) (M := X) hq hr le_rfl
  simp only [Nat.div_self hq] at htrace
  have hF : residueCount S X q r = F.card := by
    unfold residueCount count intervalCount
    congr 1
    ext n
    simp only [F, Finset.mem_filter, max_self, Set.mem_ofPred_eq]
  have hG : intervalResidueCount S q X q r = G.card := by
    unfold intervalResidueCount intervalCount
    congr 1
    ext n
    simp only [G, Finset.mem_filter, Set.mem_ofPred_eq]
  rw [hF]
  rw [hG] at htrace
  change G.card ≤ count (ResidueTrace S q r) (X / q) at htrace
  omega

/-- Increasing the right endpoint by `e` adds at most `e` occupied positions. -/
theorem intervalCount_right_add_le (S : Set ℕ) (a b e : ℕ) :
    intervalCount S a (b + e) ≤ intervalCount S a b + e := by
  let F := (Finset.Icc (max 1 a) (b + e)).filter (· ∈ S)
  let G := (Finset.Icc (max 1 a) b).filter (· ∈ S)
  have hsub : F \ G ⊆ Finset.Icc (b + 1) (b + e) := by
    intro n hn
    obtain ⟨hnF, hnG⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hI, hS⟩ := Finset.mem_filter.mp hnF
    have hnb : b < n := by
      by_contra h
      apply hnG
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hI).1, le_of_not_gt h⟩, hS⟩
    exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hI).2⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hh := Finset.card_le_card_sdiff_add_card (s := F) (t := G)
  change F.card ≤ G.card + e
  omega

/-- A multiplicative window pulls back to a window of the same shape with bounded endpoint loss. -/
theorem intervalResidueCount_mul_le_trace {S : Set ℕ} {q r N C : ℕ}
    (hq : 0 < q) (hr : r < q) (hN : q ≤ N) :
    intervalResidueCount S N (C * N) q r ≤
      intervalCount (ResidueTrace S q r) (N / q) (C * (N / q)) + C := by
  have hNbound : N ≤ q * (N / q + 1) := by
    have hh := Nat.div_add_mod N q
    have hm := Nat.mod_lt N hq
    nlinarith
  have hmul : C * N ≤ q * (C * (N / q + 1)) := by
    have hh := Nat.mul_le_mul_left C hNbound
    nlinarith
  have hdiv := Nat.div_le_div_right (c := q) hmul
  rw [Nat.mul_div_cancel_left _ hq] at hdiv
  calc
    _ ≤ intervalCount (ResidueTrace S q r) (N / q) ((C * N) / q) :=
      intervalResidueCount_le_trace hq hr hN
    _ ≤ intervalCount (ResidueTrace S q r) (N / q) (C * (N / q) + C) :=
      intervalCount_mono_bounds _ le_rfl (by nlinarith)
    _ ≤ _ := intervalCount_right_add_le _ _ _ _

theorem tendsto_nat_div_const (q : ℕ) (hq : 0 < q) :
    Tendsto (fun N : ℕ => N / q) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro M
  exact ⟨M * q, fun N hN => (Nat.le_div_iff_mul_le hq).mpr hN⟩

/-- Each fixed residue has eventual density at most the extremal upper density. -/
theorem Permutable.eventually_residueDensityRatio_lt_alpha {S : Set ℕ} (hS : Permutable S)
    {q r : ℕ} (hq : 0 < q) (hr : r < q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, residueDensityRatio S X q r < alpha + ε := by
  let T := ResidueTrace S q r
  have hT : Permutable T := hS.residueTrace q r hq
  have ht : ∀ᶠ M in atTop, densityRatio T M < alpha + ε / 2 :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hT.upperDensity_le_alpha (by linarith))
      (densityRatio_bddAbove T)
  have hdiv := tendsto_nat_div_const q hq
  have hsmall : ∀ᶠ X : ℕ in atTop, (q : ℝ) / X < ε / 2 :=
    (tendsto_order.mp (tendsto_natCast_atTop_atTop.const_div_atTop (q : ℝ))).2 _ (by positivity)
  filter_upwards [hdiv.eventually ht, hdiv.eventually_ge_atTop 1, hsmall, eventually_ge_atTop 1]
    with X hTX hMX hsmallX hX
  have hXR : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hMR : (0 : ℝ) < (X / q : ℕ) := by exact_mod_cast (by omega : 0 < X / q)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hc : 0 ≤ alpha + ε / 2 := by linarith [alpha_nonneg]
  have hcountT : (count T (X / q) : ℝ) < (alpha + ε / 2) * (X / q : ℕ) :=
    (div_lt_iff₀ hMR).mp hTX
  have hcount : (residueCount S X q r : ℝ) ≤ count T (X / q) + 1 := by
    exact_mod_cast residueCount_le_trace_count_add_one (S := S) (X := X) hq hr
  have hgeom : (q : ℝ) * (X / q : ℕ) ≤ X := by
    have hh := Nat.div_add_mod X q
    exact_mod_cast (by omega : q * (X / q) ≤ X)
  have hprod := mul_le_mul_of_nonneg_left hgeom hc
  have hcountq := mul_lt_mul_of_pos_left hcountT hqR
  have hcountq' := mul_le_mul_of_nonneg_left hcount hqR.le
  have herr := (div_lt_iff₀ hXR).mp hsmallX
  unfold residueDensityRatio
  apply (div_lt_iff₀ hXR).mpr
  nlinarith

/-- The residue decomposition is exact before any asymptotic normalization. -/
theorem sum_intervalResidueCount (S : Set ℕ) (a b q : ℕ) (hq : 0 < q) :
    ∑ r : Fin q, intervalResidueCount S a b q r = intervalCount S a b := by
  let F := (Finset.Icc (max 1 a) b).filter (· ∈ S)
  let f : ℕ → Fin q := fun n => ⟨n % q, Nat.mod_lt n hq⟩
  have hc := Finset.card_eq_sum_card_fiberwise
    (s := F) (t := (Finset.univ : Finset (Fin q))) (f := f) (fun _ _ => Finset.mem_univ _)
  have heq : ∀ r : Fin q, (F.filter (fun n => f n = r)).card = intervalResidueCount S a b q r := by
    intro r
    unfold intervalResidueCount intervalCount
    congr 1
    ext n
    simp only [F, Finset.mem_filter, Fin.ext_iff, f, Set.mem_ofPred_eq, Nat.mod_eq_of_lt r.isLt, and_assoc]
  change (∑ r : Fin q, intervalResidueCount S a b q r) = F.card
  rw [hc]
  exact Finset.sum_congr rfl (fun r _ => (heq r).symm)

theorem sum_residueCount (S : Set ℕ) (X q : ℕ) (hq : 0 < q) :
    ∑ r : Fin q, residueCount S X q r = count S X :=
  sum_intervalResidueCount S 1 X q hq

theorem windowDensityRatio_nat (S : Set ℕ) {C N : ℕ} (hC : 1 ≤ C) (hN : 1 ≤ N) :
    windowDensityRatio S C N =
      (intervalCount S N (C * N) : ℝ) / (((C - 1) * N + 1 : ℕ) : ℝ) := by
  have hf : ⌊(C : ℝ) * N⌋₊ = C * N := by rw [← Nat.cast_mul, Nat.floor_natCast]
  have hmul : C * N = (C - 1) * N + N := by
    have hh := Nat.sub_add_cancel hC
    nlinarith
  unfold windowDensityRatio
  rw [hf, intervalCount_positives, max_eq_right hN, hmul]
  congr 2
  omega

theorem windowResidueDensityRatio_nat (S : Set ℕ) {C N q r : ℕ} (hC : 1 ≤ C) (hN : 1 ≤ N) :
    windowResidueDensityRatio S C N q r =
      (q : ℝ) * (intervalResidueCount S N (C * N) q r : ℝ) / (((C - 1) * N + 1 : ℕ) : ℝ) := by
  have hf : ⌊(C : ℝ) * N⌋₊ = C * N := by rw [← Nat.cast_mul, Nat.floor_natCast]
  have hmul : C * N = (C - 1) * N + N := by
    have hh := Nat.sub_add_cancel hC
    nlinarith
  unfold windowResidueDensityRatio
  rw [hf, intervalCount_positives, max_eq_right hN, hmul]
  congr 2
  omega

/-- Each fixed residue has eventual window density at most the extremal window density. -/
theorem Permutable.eventually_windowResidueDensityRatio_lt_sigma {S : Set ℕ} (hS : Permutable S)
    {C q r : ℕ} (hC : 2 ≤ C) (hq : 0 < q) (hr : r < q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, windowResidueDensityRatio S C N q r < sigma C + ε := by
  let T := ResidueTrace S q r
  have hT : Permutable T := hS.residueTrace q r hq
  have ht : ∀ᶠ M in atTop, windowDensityRatio T C M < sigma C + ε / 2 :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt (hT.upperWindowDensity_le_sigma C) (by linarith))
      (windowDensityRatio_bddAbove T C)
  have hdiv := tendsto_nat_div_const q hq
  have hsmall : ∀ᶠ N : ℕ in atTop, ((q : ℝ) * (1 + ε / 2 + C)) / N < ε / 2 :=
    (tendsto_order.mp (tendsto_natCast_atTop_atTop.const_div_atTop ((q : ℝ) * (1 + ε / 2 + C)))).2 _ (by positivity)
  filter_upwards [hdiv.eventually ht, hdiv.eventually_ge_atTop 1, hsmall, eventually_ge_atTop q]
    with N hTN hMN hsmallN hNq
  have hN : 1 ≤ N := hq.trans_le hNq
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hc : 0 ≤ sigma C + ε / 2 := by linarith [sigma_nonneg C]
  have hc1 : sigma C + ε / 2 ≤ 1 + ε / 2 := by linarith [sigma_le_one C]
  rw [windowDensityRatio_nat T (by omega) hMN] at hTN
  have hMpos : (0 : ℝ) < (((C - 1) * (N / q) + 1 : ℕ) : ℝ) := by positivity
  have hcountT := (div_lt_iff₀ hMpos).mp hTN
  have hcount : (intervalResidueCount S N (C * N) q r : ℝ) ≤
      intervalCount T (N / q) (C * (N / q)) + C := by
    exact_mod_cast intervalResidueCount_mul_le_trace (S := S) (C := C) hq hr hNq
  have hgeom : q * ((C - 1) * (N / q) + 1) ≤ (C - 1) * N + 1 + q := by
    have hh := Nat.div_add_mod N q
    have hqm : q * (N / q) ≤ N := by omega
    have hm := Nat.mul_le_mul_left (C - 1) hqm
    nlinarith
  have hgeomR : (q : ℝ) * (((C - 1) * (N / q) + 1 : ℕ) : ℝ) ≤
      (((C - 1) * N + 1 : ℕ) : ℝ) + q := by exact_mod_cast hgeom
  have hgeomC := mul_le_mul_of_nonneg_left hgeomR hc
  have hcountq := mul_lt_mul_of_pos_left hcountT hqR
  have hcountq' := mul_le_mul_of_nonneg_left hcount hqR.le
  have hboundq := mul_le_mul_of_nonneg_left hc1 hqR.le
  have herr := (div_lt_iff₀ hNR).mp hsmallN
  have hlength : (N : ℝ) ≤ (((C - 1) * N + 1 : ℕ) : ℝ) := by
    have hCm1 : 1 ≤ C - 1 := by omega
    have hm : N ≤ (C - 1) * N + 1 := by nlinarith
    exact_mod_cast hm
  have herr' := mul_le_mul_of_nonneg_left hlength (show (0 : ℝ) ≤ ε / 2 by positivity)
  rw [windowResidueDensityRatio_nat S (by omega) hN]
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (((C - 1) * N + 1 : ℕ) : ℝ))).mpr
  nlinarith

end
end Erdos197Density

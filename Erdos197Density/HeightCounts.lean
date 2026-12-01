import Erdos197Density.Residues
import Erdos197Density.NominalCounts
import Erdos197Density.HeightSpan

namespace Erdos197Density
namespace TransferCounts

open Classical
open PhaseGrid

theorem card_residue_in_real_interval (T : Finset ℕ) (d a : ℕ) (hd : 0 < d)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hT : ∀ n ∈ T, u ≤ (n : ℝ) ∧ (n : ℝ) ≤ v ∧ n % d = a % d) :
    (T.card : ℝ) ≤ (v - u) / d + 3 := by
  let L := ⌈u⌉₊
  let U := ⌈v + 1⌉₊
  let B := (Finset.Ico L U).filter (fun n => n % d = a % d)
  have hLU : L ≤ U := Nat.ceil_mono (by linarith : u ≤ v + 1)
  have hsubset : T ⊆ B := by
    intro n hn
    obtain ⟨hnlo, hnhi, hnmod⟩ := hT n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨Nat.ceil_le.mpr hnlo, Nat.lt_ceil.mpr (by linarith)⟩, hnmod⟩
  have herrorQ := NominalCounts.naturalResidueInterval_error d hd a
    (by positivity : (0 : ℚ) ≤ (L : ℚ)) (by exact_mod_cast hLU : (L : ℚ) ≤ U)
  have herrorQ' : |(B.card : ℚ) - ((U : ℚ) - L) / d| < 1 := by
    simpa only [B, NominalCounts.naturalResidueInterval, Nat.ceil_natCast] using herrorQ
  have herror := (Rat.cast_lt (K := ℝ)).mpr herrorQ'
  push_cast at herror
  have hupper : (B.card : ℝ) ≤ ((U : ℝ) - L) / d + 1 := by
    have h := le_abs_self ((B.card : ℝ) - ((U : ℝ) - L) / d)
    linarith
  have hLlo : u ≤ (L : ℝ) := Nat.le_ceil u
  have hUhi : (U : ℝ) < v + 2 := by
    have h := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ v + 1)
    change (⌈v + 1⌉₊ : ℝ) < v + 2
    linarith
  have hround : (U : ℝ) - L ≤ v - u + 2 := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hroundDiv := div_le_div_of_nonneg_right hround hd0.le
  have htwo : (2 : ℝ) / d ≤ 2 := (div_le_iff₀ hd0).mpr (by linarith)
  have heq : (v - u + 2) / (d : ℝ) = (v - u) / d + 2 / d := by ring
  have hcard : (T.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hsubset
  rw [heq] at hroundDiv
  linarith

theorem coprime_residue_count (T : Finset ℕ) (d q a b L U : ℕ)
    (hd : 0 < d) (hq : 0 < q) (hcop : d.Coprime q) (hLU : L ≤ U)
    (hT : ∀ n ∈ T, L ≤ n ∧ n < U ∧ n % d = a % d ∧ n % q = b % q) :
    (T.card : ℝ) ≤ ((U : ℝ) - L) / ((d : ℝ) * q) + 1 := by
  let r := Nat.chineseRemainder hcop a b
  have hsubset : T ⊆ NominalCounts.naturalResidueInterval (d * q) r.val (L : ℚ) (U : ℚ) := by
    intro n hn
    obtain ⟨hnL, hnU, hnD, hnQ⟩ := hT n hn
    have hD : Nat.ModEq d n r.val := (show Nat.ModEq d n a from hnD).trans r.property.1.symm
    have hQ : Nat.ModEq q n r.val := (show Nat.ModEq q n b from hnQ).trans r.property.2.symm
    have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hD, hQ⟩
    exact NominalCounts.mem_naturalResidueInterval.mpr
      ⟨by exact_mod_cast hnL, by exact_mod_cast hnU, hmod⟩
  have herror := NominalCounts.naturalResidueInterval_error (d * q) (by positivity) r.val
    (by positivity : (0 : ℚ) ≤ (L : ℚ)) (by exact_mod_cast hLU : (L : ℚ) ≤ U)
  have herrorR := (Rat.cast_lt (K := ℝ)).mpr herror
  push_cast at herrorR
  have hcard : (T.card : ℝ) ≤ (NominalCounts.naturalResidueInterval (d * q) r.val (L : ℚ) (U : ℚ)).card := by
    exact_mod_cast Finset.card_le_card hsubset
  have h := le_abs_self
    (((NominalCounts.naturalResidueInterval (d * q) r.val (L : ℚ) (U : ℚ)).card : ℝ) -
      ((U : ℝ) - L) / ((d : ℝ) * q))
  linarith

theorem odd_coprime_heightModulus {d : ℕ} (hd : Odd d) (j : ℕ) : d.Coprime (heightModulus j) := by
  rw [heightModulus_eq_clog]
  exact Nat.Coprime.pow_right _ hd.coprime_two_right

theorem height_layer_residue_count_for (F : PhaseEvolution) (k X d a : ℕ) (hk : 0 < k) (hd : Odd d)
    (hXlo : 2 ^ k ≤ X) (hXhi : X ≤ 2 ^ (k + 1)) :
    (layerResidueCount F.heightPoints k X d a : ℝ) ≤
      (1240 * 244 * (Nat.clog 2 246 + 1) : ℝ) * (2 : ℝ) ^ k / ((d : ℝ) * k) + 1 := by
  let T := (Finset.Ico (2 ^ k) X).filter
    (fun n => n ∈ F.heightPoints ∧ n % d = a % d)
  by_cases hempty : T = ∅
  · change (T.card : ℝ) ≤ _
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨n₀, hn₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hpointLayer : ∀ n ∈ T, PhaseEvolution.layer n = k := by
      intro n hn
      have hb := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
      exact Nat.log_eq_of_pow_le_of_lt_pow hb.1 (hb.2.trans_le hXhi)
    have hn₀H := (Finset.mem_filter.mp hn₀).2.1
    obtain ⟨_, s, color, hs, hslo, hshi, _, _, _⟩ := hn₀H
    rw [hpointLayer n₀ hn₀] at hslo hshi
    obtain ⟨r, hr, hresidue⟩ := PhaseEvolution.changingAddress_single_residue hs
    let q := heightModulus (heightIncreaseCount color s)
    have hT : ∀ n ∈ T, 2 ^ k ≤ n ∧ n < X ∧ n % d = a % d ∧ n % q = r % q := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hnb := Finset.mem_Ico.mp hn'.1
      obtain ⟨_, t, c, ht, htlo, hthi, _, hchange, _⟩ := hn'.2.1
      rw [hpointLayer n hn] at htlo hthi
      have hsmod := heightStage_mod_sixty hs
      have htmod := heightStage_mod_sixty ht
      have hts : t = s := by omega
      rw [hts] at ht hchange
      have hcolor : color = c := by
        simpa only [hs, Option.some.injEq, StageOperation.increaseHeight.injEq] using ht
      rw [← hcolor] at hchange
      have hmod := (hresidue n).mp hchange
      refine ⟨hnb.1, hnb.2, hn'.2.2, ?_⟩
      simpa only [q, Nat.mod_eq_of_lt hr] using hmod
    have hcount := coprime_residue_count T d q a r (2 ^ k) X hd.pos (heightModulus_pos _)
      (odd_coprime_heightModulus hd _) hXlo hT
    have hqScale := layer_le_heightModulus 3 k s color hs (by omega)
    have hqScaleR : (k : ℝ) ≤ (1240 * 244 * (Nat.clog 2 246 + 1) : ℝ) * q := by
      exact_mod_cast hqScale
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd.pos
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hqR : (0 : ℝ) < q := by exact_mod_cast heightModulus_pos (heightIncreaseCount color s)
    have hXupper : (X : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
      have hcast : (X : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hXhi
      simpa only [pow_succ, mul_comm] using hcast
    have hfrac : ((X : ℝ) - (2 : ℝ) ^ k) / ((d : ℝ) * q) ≤
        (1240 * 244 * (Nat.clog 2 246 + 1) : ℝ) * (2 : ℝ) ^ k / ((d : ℝ) * k) := by
      calc
        _ ≤ (2 : ℝ) ^ k / ((d : ℝ) * q) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          have hm := mul_le_mul_of_nonneg_left hqScaleR (show (0 : ℝ) ≤ (2 : ℝ) ^ k * d by positivity)
          nlinarith
    change (T.card : ℝ) ≤ _
    push_cast at hcount
    linarith

theorem height_layer_residue_count (k X d a : ℕ) (hk : 0 < k) (hd : Odd d)
    (hXlo : 2 ^ k ≤ X) (hXhi : X ≤ 2 ^ (k + 1)) :
    (layerResidueCount PhaseGrid.evolution.heightPoints k X d a : ℝ) ≤
      (1240 * 244 * (Nat.clog 2 246 + 1) : ℝ) * (2 : ℝ) ^ k / ((d : ℝ) * k) + 1 :=
  height_layer_residue_count_for PhaseGrid.evolution k X d a hk hd hXlo hXhi

end TransferCounts
end Erdos197Density

import Erdos197Density.RowData.Getter16
import Erdos197Density.Rows.WordScores

/-! Verified completeness and a coupled-score bound through length sixteen. -/

namespace Erdos197Density.Rows

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem completeRowWitness0_checked : checkSeed completeRowWitness0 = true := by decide +kernel

theorem completeRowWitness0_valid : TableSorted completeRowWitness0.table ∧ TableComplete 0 completeRowWitness0.table :=
  checkSeed_sound completeRowWitness0_checked

theorem completeRowWitness1_checked : checkSeed completeRowWitness1 = true := by decide +kernel

theorem completeRowWitness1_valid : TableSorted completeRowWitness1.table ∧ TableComplete 1 completeRowWitness1.table :=
  checkSeed_sound completeRowWitness1_checked

theorem completeRowWitness2_checked : checkSeed completeRowWitness2 = true := by decide +kernel

theorem completeRowWitness2_valid : TableSorted completeRowWitness2.table ∧ TableComplete 2 completeRowWitness2.table :=
  checkSeed_sound completeRowWitness2_checked

theorem completeRowWitness3_checked : checkLayer completeRowWitness2 completeRowWitness2 completeRowWitness1 completeRowWitness3 = true := by
  decide +kernel

theorem completeRowWitness3_valid : TableSorted completeRowWitness3.table ∧ TableComplete 3 completeRowWitness3.table :=
  checkLayer_sound (n := 1) (by decide) rfl
    completeRowWitness2_valid.2 completeRowWitness2_valid.2 completeRowWitness1_valid.2
    completeRowWitness2_valid.1 completeRowWitness2_valid.1 completeRowWitness1_valid.1 completeRowWitness3_checked

theorem completeRowWitness4_checked : checkLayer completeRowWitness3 completeRowWitness2 completeRowWitness2 completeRowWitness4 = true := by
  decide +kernel

theorem completeRowWitness4_valid : TableSorted completeRowWitness4.table ∧ TableComplete 4 completeRowWitness4.table :=
  checkLayer_sound (n := 2) (by decide) rfl
    completeRowWitness3_valid.2 completeRowWitness2_valid.2 completeRowWitness2_valid.2
    completeRowWitness3_valid.1 completeRowWitness2_valid.1 completeRowWitness2_valid.1 completeRowWitness4_checked

theorem completeRowWitness5_checked : checkLayer completeRowWitness4 completeRowWitness3 completeRowWitness2 completeRowWitness5 = true := by
  decide +kernel

theorem completeRowWitness5_valid : TableSorted completeRowWitness5.table ∧ TableComplete 5 completeRowWitness5.table :=
  checkLayer_sound (n := 3) (by decide) rfl
    completeRowWitness4_valid.2 completeRowWitness3_valid.2 completeRowWitness2_valid.2
    completeRowWitness4_valid.1 completeRowWitness3_valid.1 completeRowWitness2_valid.1 completeRowWitness5_checked

theorem completeRowWitness6_checked : checkLayer completeRowWitness5 completeRowWitness3 completeRowWitness3 completeRowWitness6 = true := by
  decide +kernel

theorem completeRowWitness6_valid : TableSorted completeRowWitness6.table ∧ TableComplete 6 completeRowWitness6.table :=
  checkLayer_sound (n := 4) (by decide) rfl
    completeRowWitness5_valid.2 completeRowWitness3_valid.2 completeRowWitness3_valid.2
    completeRowWitness5_valid.1 completeRowWitness3_valid.1 completeRowWitness3_valid.1 completeRowWitness6_checked

theorem completeRowWitness7_checked : checkLayer completeRowWitness6 completeRowWitness4 completeRowWitness3 completeRowWitness7 = true := by
  decide +kernel

theorem completeRowWitness7_valid : TableSorted completeRowWitness7.table ∧ TableComplete 7 completeRowWitness7.table :=
  checkLayer_sound (n := 5) (by decide) rfl
    completeRowWitness6_valid.2 completeRowWitness4_valid.2 completeRowWitness3_valid.2
    completeRowWitness6_valid.1 completeRowWitness4_valid.1 completeRowWitness3_valid.1 completeRowWitness7_checked

theorem completeRowWitness8_checked : checkLayer completeRowWitness7 completeRowWitness4 completeRowWitness4 completeRowWitness8 = true := by
  decide +kernel

theorem completeRowWitness8_valid : TableSorted completeRowWitness8.table ∧ TableComplete 8 completeRowWitness8.table :=
  checkLayer_sound (n := 6) (by decide) rfl
    completeRowWitness7_valid.2 completeRowWitness4_valid.2 completeRowWitness4_valid.2
    completeRowWitness7_valid.1 completeRowWitness4_valid.1 completeRowWitness4_valid.1 completeRowWitness8_checked

theorem completeRowWitness9_checked : checkLayer completeRowWitness8 completeRowWitness5 completeRowWitness4 completeRowWitness9 = true := by
  decide +kernel

theorem completeRowWitness9_valid : TableSorted completeRowWitness9.table ∧ TableComplete 9 completeRowWitness9.table :=
  checkLayer_sound (n := 7) (by decide) rfl
    completeRowWitness8_valid.2 completeRowWitness5_valid.2 completeRowWitness4_valid.2
    completeRowWitness8_valid.1 completeRowWitness5_valid.1 completeRowWitness4_valid.1 completeRowWitness9_checked

theorem completeRowWitness10_checked : checkLayer completeRowWitness9 completeRowWitness5 completeRowWitness5 completeRowWitness10 = true := by
  decide +kernel

theorem completeRowWitness10_valid : TableSorted completeRowWitness10.table ∧ TableComplete 10 completeRowWitness10.table :=
  checkLayer_sound (n := 8) (by decide) rfl
    completeRowWitness9_valid.2 completeRowWitness5_valid.2 completeRowWitness5_valid.2
    completeRowWitness9_valid.1 completeRowWitness5_valid.1 completeRowWitness5_valid.1 completeRowWitness10_checked

theorem completeRowWitness11_checked : checkLayer completeRowWitness10 completeRowWitness6 completeRowWitness5 completeRowWitness11 = true := by
  decide +kernel

theorem completeRowWitness11_valid : TableSorted completeRowWitness11.table ∧ TableComplete 11 completeRowWitness11.table :=
  checkLayer_sound (n := 9) (by decide) rfl
    completeRowWitness10_valid.2 completeRowWitness6_valid.2 completeRowWitness5_valid.2
    completeRowWitness10_valid.1 completeRowWitness6_valid.1 completeRowWitness5_valid.1 completeRowWitness11_checked

theorem completeRowWitness12_checked : checkLayer completeRowWitness11 completeRowWitness6 completeRowWitness6 completeRowWitness12 = true := by
  decide +kernel

theorem completeRowWitness12_valid : TableSorted completeRowWitness12.table ∧ TableComplete 12 completeRowWitness12.table :=
  checkLayer_sound (n := 10) (by decide) rfl
    completeRowWitness11_valid.2 completeRowWitness6_valid.2 completeRowWitness6_valid.2
    completeRowWitness11_valid.1 completeRowWitness6_valid.1 completeRowWitness6_valid.1 completeRowWitness12_checked

theorem completeRowWitness13_checked : checkLayer completeRowWitness12 completeRowWitness7 completeRowWitness6 completeRowWitness13 = true := by
  decide +kernel

theorem completeRowWitness13_valid : TableSorted completeRowWitness13.table ∧ TableComplete 13 completeRowWitness13.table :=
  checkLayer_sound (n := 11) (by decide) rfl
    completeRowWitness12_valid.2 completeRowWitness7_valid.2 completeRowWitness6_valid.2
    completeRowWitness12_valid.1 completeRowWitness7_valid.1 completeRowWitness6_valid.1 completeRowWitness13_checked

theorem completeRowWitness14_checked : checkLayer completeRowWitness13 completeRowWitness7 completeRowWitness7 completeRowWitness14 = true := by
  decide +kernel

theorem completeRowWitness14_valid : TableSorted completeRowWitness14.table ∧ TableComplete 14 completeRowWitness14.table :=
  checkLayer_sound (n := 12) (by decide) rfl
    completeRowWitness13_valid.2 completeRowWitness7_valid.2 completeRowWitness7_valid.2
    completeRowWitness13_valid.1 completeRowWitness7_valid.1 completeRowWitness7_valid.1 completeRowWitness14_checked

theorem completeRowWitness15_checked : checkLayer completeRowWitness14 completeRowWitness8 completeRowWitness7 completeRowWitness15 = true := by
  decide +kernel

theorem completeRowWitness15_valid : TableSorted completeRowWitness15.table ∧ TableComplete 15 completeRowWitness15.table :=
  checkLayer_sound (n := 13) (by decide) rfl
    completeRowWitness14_valid.2 completeRowWitness8_valid.2 completeRowWitness7_valid.2
    completeRowWitness14_valid.1 completeRowWitness8_valid.1 completeRowWitness7_valid.1 completeRowWitness15_checked

theorem completeRowWitness16_checked : checkLayer completeRowWitness15 completeRowWitness8 completeRowWitness8 completeRowWitness16 = true := by
  decide +kernel

theorem completeRowWitness16_valid : TableSorted completeRowWitness16.table ∧ TableComplete 16 completeRowWitness16.table :=
  checkLayer_sound (n := 14) (by decide) rfl
    completeRowWitness15_valid.2 completeRowWitness8_valid.2 completeRowWitness8_valid.2
    completeRowWitness15_valid.1 completeRowWitness8_valid.1 completeRowWitness8_valid.1 completeRowWitness16_checked

theorem sixteen_row_joint_table_checked :
    checkTableBound .joint 16 1 88 completeRowWitness16.table = true := by
  decide +kernel

theorem sixteen_row_joint_bound {w : Fin 16 → Bool} {rank : ℕ → ℕ}
    (ha : Admissible (Set.Iio 16) rank) (cut : ℕ)
    (hp : ∀ i : Fin 16, w i = true ↔ rank i.val < cut) :
    jointScore (fun i => some (w i)) 1 ≤ 88 :=
  complete_bound_of_table_check sixteen_row_joint_table_checked completeRowWitness16_valid.2 ha cut hp

theorem actual_sixteen_row_joint_bound {S : Set ℕ} {rank : ℕ → ℕ}
    (ha : Admissible S rank) (cut base step : ℕ) (hstep : 0 < step)
    (hfull : ∀ i : Fin 16, base + step * i.val ∈ S) :
    jointScore (fun i : Fin 16 => some (decide (rank (base + step * i.val) < cut))) 1 ≤ 88 := by
  have hrank : Admissible (Set.Iio 16) (fun i => rank (base + step * i)) :=
    (ha.affine base step hstep).mono (fun i hi => hfull ⟨i, hi⟩)
  exact sixteen_row_joint_bound hrank cut (by intro i; simp)

end Erdos197Density.Rows

import Erdos197Density.Rows.CompleteBatch.Bounds
import Erdos197Density.Rows.CompleteBatch.Certificates
import Erdos197Density.Rows.ShortReduction

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.ShortReductionChecks

open Erdos197Density.Rows

def ReducedInputValid (i : ℕ) : Prop :=
  BoundForRows (reducedRowInputs i).kind (reducedRowInputs i).gap
    (reducedRowInputs i).length (reducedRowInputs i).holes (reducedRowInputs i).upper

theorem reducedComplete000_valid : ReducedInputValid 0 := by
  change BoundForRows .joint 1 4 0 20
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert004 (q := 1) (u := 20) (by decide +kernel)

theorem reducedComplete001_valid : ReducedInputValid 1 := by
  change BoundForRows .joint 1 5 0 24
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert005 (q := 1) (u := 24) (by decide +kernel)

theorem reducedComplete002_valid : ReducedInputValid 2 := by
  change BoundForRows .joint 1 6 0 32
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert006 (q := 1) (u := 32) (by decide +kernel)

theorem reducedComplete003_valid : ReducedInputValid 3 := by
  change BoundForRows .joint 1 7 0 36
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert007 (q := 1) (u := 36) (by decide +kernel)

theorem reducedComplete004_valid : ReducedInputValid 4 := by
  change BoundForRows .joint 1 8 0 44
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert008 (q := 1) (u := 44) (by decide +kernel)

theorem reducedComplete005_valid : ReducedInputValid 5 := by
  change BoundForRows .joint 1 9 0 48
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert009 (q := 1) (u := 48) (by decide +kernel)

theorem reducedComplete006_valid : ReducedInputValid 6 := by
  change BoundForRows .joint 1 10 0 52
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert010 (q := 1) (u := 52) (by decide +kernel)

theorem reducedComplete007_valid : ReducedInputValid 7 := by
  change BoundForRows .joint 1 11 0 60
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert011 (q := 1) (u := 60) (by decide +kernel)

theorem reducedComplete008_valid : ReducedInputValid 8 := by
  change BoundForRows .joint 1 12 0 64
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert012 (q := 1) (u := 64) (by decide +kernel)

theorem reducedComplete009_valid : ReducedInputValid 9 := by
  change BoundForRows .joint 1 13 0 72
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert013 (q := 1) (u := 72) (by decide +kernel)

theorem reducedComplete010_valid : ReducedInputValid 10 := by
  change BoundForRows .joint 1 14 0 76
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert014 (q := 1) (u := 76) (by decide +kernel)

theorem reducedComplete011_valid : ReducedInputValid 11 := by
  change BoundForRows .joint 1 15 0 84
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert015 (q := 1) (u := 84) (by decide +kernel)

theorem reducedComplete012_valid : ReducedInputValid 12 := by
  change BoundForRows .joint 1 16 0 88
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert016 (q := 1) (u := 88) (by decide +kernel)

theorem reducedComplete013_valid : ReducedInputValid 13 := by
  change BoundForRows .joint 1 17 0 96
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert017 (q := 1) (u := 96) (by decide +kernel)

theorem reducedComplete014_valid : ReducedInputValid 14 := by
  change BoundForRows .joint 1 18 0 100
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert018 (q := 1) (u := 100) (by decide +kernel)

theorem reducedComplete015_valid : ReducedInputValid 15 := by
  change BoundForRows .joint 1 19 0 108
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert019 (q := 1) (u := 108) (by decide +kernel)

theorem reducedComplete016_valid : ReducedInputValid 16 := by
  change BoundForRows .joint 1 20 0 112
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert020 (q := 1) (u := 112) (by decide +kernel)

theorem reducedComplete017_valid : ReducedInputValid 17 := by
  change BoundForRows .joint 2 7 0 32
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert007 (q := 2) (u := 32) (by decide +kernel)

theorem reducedComplete018_valid : ReducedInputValid 18 := by
  change BoundForRows .joint 2 8 0 40
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert008 (q := 2) (u := 40) (by decide +kernel)

theorem reducedComplete019_valid : ReducedInputValid 19 := by
  change BoundForRows .joint 2 9 0 32
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert009 (q := 2) (u := 32) (by decide +kernel)

theorem reducedComplete020_valid : ReducedInputValid 20 := by
  change BoundForRows .joint 2 10 0 40
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert010 (q := 2) (u := 40) (by decide +kernel)

theorem reducedComplete021_valid : ReducedInputValid 21 := by
  change BoundForRows .joint 2 11 0 40
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert011 (q := 2) (u := 40) (by decide +kernel)

theorem reducedComplete022_valid : ReducedInputValid 22 := by
  change BoundForRows .joint 3 10 0 44
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert010 (q := 3) (u := 44) (by decide +kernel)

theorem reducedComplete023_valid : ReducedInputValid 23 := by
  change BoundForRows .joint 3 11 0 44
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert011 (q := 3) (u := 44) (by decide +kernel)

theorem reducedComplete024_valid : ReducedInputValid 24 := by
  change BoundForRows .joint 4 9 0 20
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert009 (q := 4) (u := 20) (by decide +kernel)

theorem reducedComplete025_valid : ReducedInputValid 25 := by
  change BoundForRows .joint 6 11 0 16
  exact CompleteBatch.bound (joint := true) CompleteBatch.cert011 (q := 6) (u := 16) (by decide +kernel)

theorem reducedComplete026_valid : ReducedInputValid 26 := by
  change BoundForRows .single 2 5 0 4
  exact CompleteBatch.bound (joint := false) CompleteBatch.cert005 (q := 2) (u := 4) (by decide +kernel)

theorem reducedComplete027_valid : ReducedInputValid 27 := by
  change BoundForRows .single 2 6 0 6
  exact CompleteBatch.bound (joint := false) CompleteBatch.cert006 (q := 2) (u := 6) (by decide +kernel)

theorem reducedComplete028_valid : ReducedInputValid 28 := by
  change BoundForRows .single 2 7 0 6
  exact CompleteBatch.bound (joint := false) CompleteBatch.cert007 (q := 2) (u := 6) (by decide +kernel)

theorem reducedComplete029_valid : ReducedInputValid 29 := by
  change BoundForRows .single 2 8 0 8
  exact CompleteBatch.bound (joint := false) CompleteBatch.cert008 (q := 2) (u := 8) (by decide +kernel)

theorem reducedComplete030_valid : ReducedInputValid 30 := by
  change BoundForRows .single 2 9 0 8
  exact CompleteBatch.bound (joint := false) CompleteBatch.cert009 (q := 2) (u := 8) (by decide +kernel)

theorem reducedComplete031_valid : ReducedInputValid 31 := by
  change BoundForRows .single 2 10 0 8
  exact CompleteBatch.bound (joint := false) CompleteBatch.cert010 (q := 2) (u := 8) (by decide +kernel)

theorem reducedComplete032_valid : ReducedInputValid 32 := by
  change BoundForRows .single 2 11 0 10
  exact CompleteBatch.bound (joint := false) CompleteBatch.cert011 (q := 2) (u := 10) (by decide +kernel)

theorem reducedComplete033_valid : ReducedInputValid 33 := by
  change BoundForRows .single 2 12 0 10
  exact CompleteBatch.bound (joint := false) CompleteBatch.cert012 (q := 2) (u := 10) (by decide +kernel)

theorem reducedComplete034_valid : ReducedInputValid 34 := by
  change BoundForRows .single 2 13 0 12
  exact CompleteBatch.bound (joint := false) CompleteBatch.cert013 (q := 2) (u := 12) (by decide +kernel)

theorem reducedComplete035_valid : ReducedInputValid 35 := by
  change BoundForRows .single 2 14 0 12
  exact CompleteBatch.bound (joint := false) CompleteBatch.cert014 (q := 2) (u := 12) (by decide +kernel)

theorem reducedComplete036_valid : ReducedInputValid 36 := by
  change BoundForRows .single 2 15 0 14
  exact CompleteBatch.bound (joint := false) CompleteBatch.cert015 (q := 2) (u := 14) (by decide +kernel)

theorem reducedComplete037_valid : ReducedInputValid 37 := by
  change BoundForRows .single 4 9 0 6
  exact CompleteBatch.bound (joint := false) CompleteBatch.cert009 (q := 4) (u := 6) (by decide +kernel)

theorem reducedComplete038_valid : ReducedInputValid 38 := by
  change BoundForRows .single 4 10 0 8
  exact CompleteBatch.bound (joint := false) CompleteBatch.cert010 (q := 4) (u := 8) (by decide +kernel)

theorem reducedComplete039_valid : ReducedInputValid 39 := by
  change BoundForRows .single 6 11 0 8
  exact CompleteBatch.bound (joint := false) CompleteBatch.cert011 (q := 6) (u := 8) (by decide +kernel)

theorem reducedComplete040_valid : ReducedInputValid 40 := by
  change BoundForRows .single 8 15 0 10
  exact CompleteBatch.bound (joint := false) CompleteBatch.cert015 (q := 8) (u := 10) (by decide +kernel)

theorem reducedComplete_valid : ∀ i, i < 41 → ReducedInputValid i := by
  have hall : ∀ i ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] : List ℕ), ReducedInputValid i := by
    simp only [List.forall_mem_cons, List.forall_mem_nil]
    exact ⟨reducedComplete000_valid, ⟨reducedComplete001_valid, ⟨reducedComplete002_valid, ⟨reducedComplete003_valid, ⟨reducedComplete004_valid, ⟨reducedComplete005_valid, ⟨reducedComplete006_valid, ⟨reducedComplete007_valid, ⟨reducedComplete008_valid, ⟨reducedComplete009_valid, ⟨reducedComplete010_valid, ⟨reducedComplete011_valid, ⟨reducedComplete012_valid, ⟨reducedComplete013_valid, ⟨reducedComplete014_valid, ⟨reducedComplete015_valid, ⟨reducedComplete016_valid, ⟨reducedComplete017_valid, ⟨reducedComplete018_valid, ⟨reducedComplete019_valid, ⟨reducedComplete020_valid, ⟨reducedComplete021_valid, ⟨reducedComplete022_valid, ⟨reducedComplete023_valid, ⟨reducedComplete024_valid, ⟨reducedComplete025_valid, ⟨reducedComplete026_valid, ⟨reducedComplete027_valid, ⟨reducedComplete028_valid, ⟨reducedComplete029_valid, ⟨reducedComplete030_valid, ⟨reducedComplete031_valid, ⟨reducedComplete032_valid, ⟨reducedComplete033_valid, ⟨reducedComplete034_valid, ⟨reducedComplete035_valid, ⟨reducedComplete036_valid, ⟨reducedComplete037_valid, ⟨reducedComplete038_valid, ⟨reducedComplete039_valid, ⟨reducedComplete040_valid, by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  intro i hi
  apply hall i
  change i ∈ List.range 41
  exact List.mem_range.mpr hi

theorem reducedInputMeta_zero (i : ℕ) (hi : 1001 ≤ i) : reducedRowInputMeta i = 0 := by
  change (if i < 500 then _ else _) = 0
  rw [ite_eq_right (by omega : ¬ i < 500)]
  change (if i - 500 < 250 then _ else _) = 0
  rw [ite_eq_right (by omega : ¬ i - 500 < 250)]
  change (if i - 500 - 250 < 251 then _ else 0) = 0
  rw [ite_eq_right (by omega : ¬ i - 500 - 250 < 251)]

theorem reducedInputs_valid (hshort : ReducedShortBoundsValid) : ∀ i, ReducedInputValid i := by
  intro i
  by_cases hc : i < 41
  · exact reducedComplete_valid i hc
  · by_cases hs : i < 1001
    · have h := reducedShortInput_valid hshort (i - 41) (by omega)
      have he : 41 + (i - 41) = i := by omega
      simpa only [he, ReducedInputValid] using h
    · have hz := reducedInputMeta_zero i (by omega)
      simpa [ReducedInputValid, reducedRowInputs, hz, trivialWordBound] using
        trivial_boundForRows .single 0 0 0

end Erdos197Density.Rows.ShortReductionChecks

import Erdos197Density.Rows.ShortReductionChecks.Inputs
import Erdos197Density.Rows.ShortReductionChecks.Row012
import Erdos197Density.Rows.ShortReductionChecks.Row011
import Erdos197Density.Rows.ShortReductionChecks.Restore010
import Erdos197Density.Rows.ShortReductionChecks.Restore009

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.ShortReductionChecks

open Erdos197Density.Rows

theorem reducedRowChecks : ∀ i, i < 1602 → (checkSparseEntry reducedRowBounds reducedRowInputs) i = true := by
  have hchunks : ∀ block ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] : List ℕ),
      checkRange 1602 (block * 16) 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
    simp (config := { maxSteps := 2000000 }) only [List.forall_mem_cons, List.forall_mem_nil]
    exact ⟨reducedRowCheck000, ⟨reducedRowCheck001, ⟨reducedRowCheck002, ⟨reducedRowCheck003, ⟨reducedRowCheck004, ⟨reducedRowCheck005, ⟨reducedRowCheck006, ⟨reducedRowCheck007, ⟨reducedRowCheck008, ⟨reducedRowCheck009, ⟨reducedRowCheck010, ⟨reducedRowCheck011, ⟨reducedRowCheck012, ⟨reducedRowCheck013, ⟨reducedRowCheck014, ⟨reducedRowCheck015, ⟨reducedRowCheck016, ⟨reducedRowCheck017, ⟨reducedRowCheck018, ⟨reducedRowCheck019, ⟨reducedRowCheck020, ⟨reducedRowCheck021, ⟨reducedRowCheck022, ⟨reducedRowCheck023, ⟨reducedRowCheck024, ⟨reducedRowCheck025, ⟨reducedRowCheck026, ⟨reducedRowCheck027, ⟨reducedRowCheck028, ⟨reducedRowCheck029, ⟨reducedRowCheck030, ⟨reducedRowCheck031, ⟨reducedRowCheck032, ⟨reducedRowCheck033, ⟨reducedRowCheck034, ⟨reducedRowCheck035, ⟨reducedRowCheck036, ⟨reducedRowCheck037, ⟨reducedRowCheck038, ⟨reducedRowCheck039, ⟨reducedRowCheck040, ⟨reducedRowCheck041, ⟨reducedRowCheck042, ⟨reducedRowCheck043, ⟨reducedRowCheck044, ⟨reducedRowCheck045, ⟨reducedRowCheck046, ⟨reducedRowCheck047, ⟨reducedRowCheck048, ⟨reducedRowCheck049, ⟨reducedRowCheck050, ⟨reducedRowCheck051, ⟨reducedRowCheck052, ⟨reducedRowCheck053, ⟨reducedRowCheck054, ⟨reducedRowCheck055, ⟨reducedRowCheck056, ⟨reducedRowCheck057, ⟨reducedRowCheck058, ⟨reducedRowCheck059, ⟨reducedRowCheck060, ⟨reducedRowCheck061, ⟨reducedRowCheck062, ⟨reducedRowCheck063, ⟨reducedRowCheck064, ⟨reducedRowCheck065, ⟨reducedRowCheck066, ⟨reducedRowCheck067, ⟨reducedRowCheck068, ⟨reducedRowCheck069, ⟨reducedRowCheck070, ⟨reducedRowCheck071, ⟨reducedRowCheck072, ⟨reducedRowCheck073, ⟨reducedRowCheck074, ⟨reducedRowCheck075, ⟨reducedRowCheck076, ⟨reducedRowCheck077, ⟨reducedRowCheck078, ⟨reducedRowCheck079, ⟨reducedRowCheck080, ⟨reducedRowCheck081, ⟨reducedRowCheck082, ⟨reducedRowCheck083, ⟨reducedRowCheck084, ⟨reducedRowCheck085, ⟨reducedRowCheck086, ⟨reducedRowCheck087, ⟨reducedRowCheck088, ⟨reducedRowCheck089, ⟨reducedRowCheck090, ⟨reducedRowCheck091, ⟨reducedRowCheck092, ⟨reducedRowCheck093, ⟨reducedRowCheck094, ⟨reducedRowCheck095, ⟨reducedRowCheck096, ⟨reducedRowCheck097, ⟨reducedRowCheck098, ⟨reducedRowCheck099, ⟨reducedRowCheck100, by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hall := rangeChecks_all (length := 1602) (step := 16) (blocks := 101)
    (by decide) (by decide) (fun block hb => hchunks block (by
      change block ∈ List.range 101
      exact List.mem_range.mpr hb))
  intro i hi
  exact List.all_eq_true.mp hall i (List.mem_range.mpr hi)

theorem reducedRestoreChecks : ∀ i, i < 1355 → checkRestoredShort i = true := by
  have hchunks : ∀ block ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] : List ℕ),
      checkRange 1355 (block * 16) 16 checkRestoredShort = true := by
    simp (config := { maxSteps := 2000000 }) only [List.forall_mem_cons, List.forall_mem_nil]
    exact ⟨reducedRestoreCheck000, ⟨reducedRestoreCheck001, ⟨reducedRestoreCheck002, ⟨reducedRestoreCheck003, ⟨reducedRestoreCheck004, ⟨reducedRestoreCheck005, ⟨reducedRestoreCheck006, ⟨reducedRestoreCheck007, ⟨reducedRestoreCheck008, ⟨reducedRestoreCheck009, ⟨reducedRestoreCheck010, ⟨reducedRestoreCheck011, ⟨reducedRestoreCheck012, ⟨reducedRestoreCheck013, ⟨reducedRestoreCheck014, ⟨reducedRestoreCheck015, ⟨reducedRestoreCheck016, ⟨reducedRestoreCheck017, ⟨reducedRestoreCheck018, ⟨reducedRestoreCheck019, ⟨reducedRestoreCheck020, ⟨reducedRestoreCheck021, ⟨reducedRestoreCheck022, ⟨reducedRestoreCheck023, ⟨reducedRestoreCheck024, ⟨reducedRestoreCheck025, ⟨reducedRestoreCheck026, ⟨reducedRestoreCheck027, ⟨reducedRestoreCheck028, ⟨reducedRestoreCheck029, ⟨reducedRestoreCheck030, ⟨reducedRestoreCheck031, ⟨reducedRestoreCheck032, ⟨reducedRestoreCheck033, ⟨reducedRestoreCheck034, ⟨reducedRestoreCheck035, ⟨reducedRestoreCheck036, ⟨reducedRestoreCheck037, ⟨reducedRestoreCheck038, ⟨reducedRestoreCheck039, ⟨reducedRestoreCheck040, ⟨reducedRestoreCheck041, ⟨reducedRestoreCheck042, ⟨reducedRestoreCheck043, ⟨reducedRestoreCheck044, ⟨reducedRestoreCheck045, ⟨reducedRestoreCheck046, ⟨reducedRestoreCheck047, ⟨reducedRestoreCheck048, ⟨reducedRestoreCheck049, ⟨reducedRestoreCheck050, ⟨reducedRestoreCheck051, ⟨reducedRestoreCheck052, ⟨reducedRestoreCheck053, ⟨reducedRestoreCheck054, ⟨reducedRestoreCheck055, ⟨reducedRestoreCheck056, ⟨reducedRestoreCheck057, ⟨reducedRestoreCheck058, ⟨reducedRestoreCheck059, ⟨reducedRestoreCheck060, ⟨reducedRestoreCheck061, ⟨reducedRestoreCheck062, ⟨reducedRestoreCheck063, ⟨reducedRestoreCheck064, ⟨reducedRestoreCheck065, ⟨reducedRestoreCheck066, ⟨reducedRestoreCheck067, ⟨reducedRestoreCheck068, ⟨reducedRestoreCheck069, ⟨reducedRestoreCheck070, ⟨reducedRestoreCheck071, ⟨reducedRestoreCheck072, ⟨reducedRestoreCheck073, ⟨reducedRestoreCheck074, ⟨reducedRestoreCheck075, ⟨reducedRestoreCheck076, ⟨reducedRestoreCheck077, ⟨reducedRestoreCheck078, ⟨reducedRestoreCheck079, ⟨reducedRestoreCheck080, ⟨reducedRestoreCheck081, ⟨reducedRestoreCheck082, ⟨reducedRestoreCheck083, ⟨reducedRestoreCheck084, by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hall := rangeChecks_all (length := 1355) (step := 16) (blocks := 85)
    (by decide) (by decide) (fun block hb => hchunks block (by
      change block ∈ List.range 85
      exact List.mem_range.mpr hb))
  intro i hi
  exact List.all_eq_true.mp hall i (List.mem_range.mpr hi)

theorem reducedRows_valid (hshort : ReducedShortBoundsValid) (kind : ScoreKind) :
    ∀ q, 0 < q → q ≤ 96 → ∀ n, n ≤ 384 → ∀ h, h ≤ 20 →
      BoundForRows kind q n h (reducedRowBounds.table kind q n h) := by
  apply sparseDP_valid reducedRowBounds reducedRowInputs (fun i => by
    simpa only [ReducedInputValid] using reducedInputs_valid hshort i)
  intro i hi
  exact reducedRowChecks i hi

theorem reducedShort_to_required (hshort : ReducedShortBoundsValid) : RequiredShortBoundsValid := by
  apply shortReduction_sound (fun kind q n h hq hqmax hn hh =>
    reducedRows_valid hshort kind q hq hqmax n hn h hh) reducedRestoreChecks

end Erdos197Density.Rows.ShortReductionChecks

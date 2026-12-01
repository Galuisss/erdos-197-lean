import Erdos197Density.Rows.ShortReduction
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.ShortReductionChecks.Row002

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.ShortReductionChecks

open Erdos197Density.Rows

theorem reducedRowCheck032 : checkRange 1602 512 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck033 : checkRange 1602 528 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck034 : checkRange 1602 544 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck035 : checkRange 1602 560 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck036 : checkRange 1602 576 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck037 : checkRange 1602 592 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck038 : checkRange 1602 608 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck039 : checkRange 1602 624 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

end Erdos197Density.Rows.ShortReductionChecks

import Erdos197Density.Rows.ShortReduction
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.ShortReductionChecks.Row000

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.ShortReductionChecks

open Erdos197Density.Rows

theorem reducedRowCheck016 : checkRange 1602 256 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck017 : checkRange 1602 272 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck018 : checkRange 1602 288 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck019 : checkRange 1602 304 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck020 : checkRange 1602 320 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck021 : checkRange 1602 336 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck022 : checkRange 1602 352 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck023 : checkRange 1602 368 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

end Erdos197Density.Rows.ShortReductionChecks

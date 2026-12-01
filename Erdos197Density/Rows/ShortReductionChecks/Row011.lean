import Erdos197Density.Rows.ShortReduction
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.ShortReductionChecks.Row009

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.ShortReductionChecks

open Erdos197Density.Rows

theorem reducedRowCheck088 : checkRange 1602 1408 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck089 : checkRange 1602 1424 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck090 : checkRange 1602 1440 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck091 : checkRange 1602 1456 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck092 : checkRange 1602 1472 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck093 : checkRange 1602 1488 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck094 : checkRange 1602 1504 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck095 : checkRange 1602 1520 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

end Erdos197Density.Rows.ShortReductionChecks

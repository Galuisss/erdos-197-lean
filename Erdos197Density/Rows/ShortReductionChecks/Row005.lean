import Erdos197Density.Rows.ShortReduction
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.ShortReductionChecks.Row003

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.ShortReductionChecks

open Erdos197Density.Rows

theorem reducedRowCheck040 : checkRange 1602 640 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck041 : checkRange 1602 656 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck042 : checkRange 1602 672 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck043 : checkRange 1602 688 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck044 : checkRange 1602 704 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck045 : checkRange 1602 720 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck046 : checkRange 1602 736 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck047 : checkRange 1602 752 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

end Erdos197Density.Rows.ShortReductionChecks

import Erdos197Density.Rows.ShortReduction
import Erdos197Density.Rows.RangeCheck

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.ShortReductionChecks

open Erdos197Density.Rows

theorem reducedRowCheck008 : checkRange 1602 128 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck009 : checkRange 1602 144 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck010 : checkRange 1602 160 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck011 : checkRange 1602 176 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck012 : checkRange 1602 192 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck013 : checkRange 1602 208 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck014 : checkRange 1602 224 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

theorem reducedRowCheck015 : checkRange 1602 240 16 (checkSparseEntry reducedRowBounds reducedRowInputs) = true := by
  decide +kernel

end Erdos197Density.Rows.ShortReductionChecks

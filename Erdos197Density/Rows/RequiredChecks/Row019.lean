import Erdos197Density.RowData.RequiredRows
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.RequiredChecks.Row017

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.RequiredChecks

open Erdos197Density.Rows

theorem requiredRowCheck0152 : checkRange 13760 2432 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0153 : checkRange 13760 2448 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0154 : checkRange 13760 2464 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0155 : checkRange 13760 2480 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0156 : checkRange 13760 2496 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0157 : checkRange 13760 2512 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0158 : checkRange 13760 2528 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0159 : checkRange 13760 2544 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

end Erdos197Density.Rows.RequiredChecks

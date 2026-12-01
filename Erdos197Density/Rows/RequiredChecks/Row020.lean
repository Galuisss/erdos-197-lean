import Erdos197Density.RowData.RequiredRows
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.RequiredChecks.Row018

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.RequiredChecks

open Erdos197Density.Rows

theorem requiredRowCheck0160 : checkRange 13760 2560 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0161 : checkRange 13760 2576 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0162 : checkRange 13760 2592 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0163 : checkRange 13760 2608 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0164 : checkRange 13760 2624 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0165 : checkRange 13760 2640 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0166 : checkRange 13760 2656 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0167 : checkRange 13760 2672 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

end Erdos197Density.Rows.RequiredChecks

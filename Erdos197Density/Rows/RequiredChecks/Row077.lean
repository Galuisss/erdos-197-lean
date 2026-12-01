import Erdos197Density.RowData.RequiredRows
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.RequiredChecks.Row075

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.RequiredChecks

open Erdos197Density.Rows

theorem requiredRowCheck0616 : checkRange 13760 9856 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0617 : checkRange 13760 9872 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0618 : checkRange 13760 9888 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0619 : checkRange 13760 9904 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0620 : checkRange 13760 9920 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0621 : checkRange 13760 9936 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0622 : checkRange 13760 9952 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0623 : checkRange 13760 9968 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

end Erdos197Density.Rows.RequiredChecks

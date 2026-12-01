import Erdos197Density.RowData.RequiredRows
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.RequiredChecks.Row051

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.RequiredChecks

open Erdos197Density.Rows

theorem requiredRowCheck0424 : checkRange 13760 6784 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0425 : checkRange 13760 6800 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0426 : checkRange 13760 6816 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0427 : checkRange 13760 6832 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0428 : checkRange 13760 6848 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0429 : checkRange 13760 6864 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0430 : checkRange 13760 6880 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0431 : checkRange 13760 6896 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

end Erdos197Density.Rows.RequiredChecks

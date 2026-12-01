import Erdos197Density.RowData.RequiredRows
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.RequiredChecks.Row000

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.RequiredChecks

open Erdos197Density.Rows

theorem requiredRowCheck0016 : checkRange 13760 256 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0017 : checkRange 13760 272 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0018 : checkRange 13760 288 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0019 : checkRange 13760 304 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0020 : checkRange 13760 320 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0021 : checkRange 13760 336 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0022 : checkRange 13760 352 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

theorem requiredRowCheck0023 : checkRange 13760 368 16 (checkSparseEntry requiredRowBounds requiredRowInputs) = true := by
  decide +kernel

end Erdos197Density.Rows.RequiredChecks

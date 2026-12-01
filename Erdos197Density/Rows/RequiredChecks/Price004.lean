import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.RowData.RequiredRows
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.RequiredChecks.Price002

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.RequiredChecks

open Erdos197Density.Rows

theorem requiredPriceCheck0032 : checkRange 3465 512 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0033 : checkRange 3465 528 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0034 : checkRange 3465 544 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0035 : checkRange 3465 560 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0036 : checkRange 3465 576 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0037 : checkRange 3465 592 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0038 : checkRange 3465 608 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0039 : checkRange 3465 624 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

end Erdos197Density.Rows.RequiredChecks

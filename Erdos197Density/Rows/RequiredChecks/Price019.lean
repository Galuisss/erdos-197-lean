import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.RowData.RequiredRows
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.RequiredChecks.Price017

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.RequiredChecks

open Erdos197Density.Rows

theorem requiredPriceCheck0152 : checkRange 3465 2432 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0153 : checkRange 3465 2448 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0154 : checkRange 3465 2464 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0155 : checkRange 3465 2480 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0156 : checkRange 3465 2496 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0157 : checkRange 3465 2512 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0158 : checkRange 3465 2528 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0159 : checkRange 3465 2544 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

end Erdos197Density.Rows.RequiredChecks

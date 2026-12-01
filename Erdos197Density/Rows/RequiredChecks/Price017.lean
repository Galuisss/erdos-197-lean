import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.RowData.RequiredRows
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.RequiredChecks.Price015

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.RequiredChecks

open Erdos197Density.Rows

theorem requiredPriceCheck0136 : checkRange 3465 2176 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0137 : checkRange 3465 2192 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0138 : checkRange 3465 2208 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0139 : checkRange 3465 2224 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0140 : checkRange 3465 2240 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0141 : checkRange 3465 2256 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0142 : checkRange 3465 2272 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0143 : checkRange 3465 2288 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

end Erdos197Density.Rows.RequiredChecks

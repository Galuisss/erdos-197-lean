import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.RowData.RequiredRows
import Erdos197Density.Rows.RangeCheck

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.RequiredChecks

open Erdos197Density.Rows

theorem requiredPriceCheck0008 : checkRange 3465 128 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0009 : checkRange 3465 144 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0010 : checkRange 3465 160 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0011 : checkRange 3465 176 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0012 : checkRange 3465 192 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0013 : checkRange 3465 208 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0014 : checkRange 3465 224 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0015 : checkRange 3465 240 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

end Erdos197Density.Rows.RequiredChecks

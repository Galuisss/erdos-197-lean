import Erdos197Density.RowData.RequiredPrices
import Erdos197Density.RowData.RequiredRows
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.RequiredChecks.Price003

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.RequiredChecks

open Erdos197Density.Rows

theorem requiredPriceCheck0040 : checkRange 3465 640 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0041 : checkRange 3465 656 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0042 : checkRange 3465 672 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0043 : checkRange 3465 688 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0044 : checkRange 3465 704 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0045 : checkRange 3465 720 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0046 : checkRange 3465 736 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

theorem requiredPriceCheck0047 : checkRange 3465 752 16 (checkPriceEntry requiredPriceWitness requiredRowBounds.table 20 96 384) = true := by
  decide +kernel

end Erdos197Density.Rows.RequiredChecks

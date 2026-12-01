import Erdos197Density.Rows.ShortReduction
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.ShortReductionChecks.Restore008

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.ShortReductionChecks

open Erdos197Density.Rows

theorem reducedRestoreCheck080 : checkRange 1355 1280 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck081 : checkRange 1355 1296 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck082 : checkRange 1355 1312 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck083 : checkRange 1355 1328 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck084 : checkRange 1355 1344 16 checkRestoredShort = true := by
  decide +kernel

end Erdos197Density.Rows.ShortReductionChecks

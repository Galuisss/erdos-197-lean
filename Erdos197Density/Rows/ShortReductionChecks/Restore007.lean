import Erdos197Density.Rows.ShortReduction
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.ShortReductionChecks.Restore005

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.ShortReductionChecks

open Erdos197Density.Rows

theorem reducedRestoreCheck056 : checkRange 1355 896 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck057 : checkRange 1355 912 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck058 : checkRange 1355 928 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck059 : checkRange 1355 944 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck060 : checkRange 1355 960 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck061 : checkRange 1355 976 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck062 : checkRange 1355 992 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck063 : checkRange 1355 1008 16 checkRestoredShort = true := by
  decide +kernel

end Erdos197Density.Rows.ShortReductionChecks

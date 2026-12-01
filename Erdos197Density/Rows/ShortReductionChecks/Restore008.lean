import Erdos197Density.Rows.ShortReduction
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.ShortReductionChecks.Restore006

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.ShortReductionChecks

open Erdos197Density.Rows

theorem reducedRestoreCheck064 : checkRange 1355 1024 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck065 : checkRange 1355 1040 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck066 : checkRange 1355 1056 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck067 : checkRange 1355 1072 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck068 : checkRange 1355 1088 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck069 : checkRange 1355 1104 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck070 : checkRange 1355 1120 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck071 : checkRange 1355 1136 16 checkRestoredShort = true := by
  decide +kernel

end Erdos197Density.Rows.ShortReductionChecks

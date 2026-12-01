import Erdos197Density.Rows.ShortReduction
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.ShortReductionChecks.Restore007

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.ShortReductionChecks

open Erdos197Density.Rows

theorem reducedRestoreCheck072 : checkRange 1355 1152 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck073 : checkRange 1355 1168 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck074 : checkRange 1355 1184 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck075 : checkRange 1355 1200 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck076 : checkRange 1355 1216 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck077 : checkRange 1355 1232 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck078 : checkRange 1355 1248 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck079 : checkRange 1355 1264 16 checkRestoredShort = true := by
  decide +kernel

end Erdos197Density.Rows.ShortReductionChecks

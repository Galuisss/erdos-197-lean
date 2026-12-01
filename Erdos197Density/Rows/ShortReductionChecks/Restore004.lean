import Erdos197Density.Rows.ShortReduction
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.ShortReductionChecks.Restore002

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.ShortReductionChecks

open Erdos197Density.Rows

theorem reducedRestoreCheck032 : checkRange 1355 512 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck033 : checkRange 1355 528 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck034 : checkRange 1355 544 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck035 : checkRange 1355 560 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck036 : checkRange 1355 576 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck037 : checkRange 1355 592 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck038 : checkRange 1355 608 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck039 : checkRange 1355 624 16 checkRestoredShort = true := by
  decide +kernel

end Erdos197Density.Rows.ShortReductionChecks

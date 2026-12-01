import Erdos197Density.Rows.ShortReduction
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.ShortReductionChecks.Restore001

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.ShortReductionChecks

open Erdos197Density.Rows

theorem reducedRestoreCheck024 : checkRange 1355 384 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck025 : checkRange 1355 400 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck026 : checkRange 1355 416 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck027 : checkRange 1355 432 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck028 : checkRange 1355 448 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck029 : checkRange 1355 464 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck030 : checkRange 1355 480 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck031 : checkRange 1355 496 16 checkRestoredShort = true := by
  decide +kernel

end Erdos197Density.Rows.ShortReductionChecks

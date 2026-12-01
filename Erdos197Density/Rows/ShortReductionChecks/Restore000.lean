import Erdos197Density.Rows.ShortReduction
import Erdos197Density.Rows.RangeCheck

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.ShortReductionChecks

open Erdos197Density.Rows

theorem reducedRestoreCheck000 : checkRange 1355 0 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck001 : checkRange 1355 16 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck002 : checkRange 1355 32 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck003 : checkRange 1355 48 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck004 : checkRange 1355 64 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck005 : checkRange 1355 80 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck006 : checkRange 1355 96 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck007 : checkRange 1355 112 16 checkRestoredShort = true := by
  decide +kernel

end Erdos197Density.Rows.ShortReductionChecks

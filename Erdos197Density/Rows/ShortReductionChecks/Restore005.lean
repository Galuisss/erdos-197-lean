import Erdos197Density.Rows.ShortReduction
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.ShortReductionChecks.Restore003

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.ShortReductionChecks

open Erdos197Density.Rows

theorem reducedRestoreCheck040 : checkRange 1355 640 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck041 : checkRange 1355 656 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck042 : checkRange 1355 672 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck043 : checkRange 1355 688 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck044 : checkRange 1355 704 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck045 : checkRange 1355 720 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck046 : checkRange 1355 736 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck047 : checkRange 1355 752 16 checkRestoredShort = true := by
  decide +kernel

end Erdos197Density.Rows.ShortReductionChecks

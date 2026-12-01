import Erdos197Density.Rows.ShortReduction
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.ShortReductionChecks.Restore004

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.ShortReductionChecks

open Erdos197Density.Rows

theorem reducedRestoreCheck048 : checkRange 1355 768 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck049 : checkRange 1355 784 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck050 : checkRange 1355 800 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck051 : checkRange 1355 816 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck052 : checkRange 1355 832 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck053 : checkRange 1355 848 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck054 : checkRange 1355 864 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck055 : checkRange 1355 880 16 checkRestoredShort = true := by
  decide +kernel

end Erdos197Density.Rows.ShortReductionChecks

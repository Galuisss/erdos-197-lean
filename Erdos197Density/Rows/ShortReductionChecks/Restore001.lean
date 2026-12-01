import Erdos197Density.Rows.ShortReduction
import Erdos197Density.Rows.RangeCheck

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.ShortReductionChecks

open Erdos197Density.Rows

theorem reducedRestoreCheck008 : checkRange 1355 128 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck009 : checkRange 1355 144 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck010 : checkRange 1355 160 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck011 : checkRange 1355 176 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck012 : checkRange 1355 192 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck013 : checkRange 1355 208 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck014 : checkRange 1355 224 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck015 : checkRange 1355 240 16 checkRestoredShort = true := by
  decide +kernel

end Erdos197Density.Rows.ShortReductionChecks

import Erdos197Density.Rows.ShortReduction
import Erdos197Density.Rows.RangeCheck
import Erdos197Density.Rows.ShortReductionChecks.Restore000

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Erdos197Density.Rows.ShortReductionChecks

open Erdos197Density.Rows

theorem reducedRestoreCheck016 : checkRange 1355 256 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck017 : checkRange 1355 272 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck018 : checkRange 1355 288 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck019 : checkRange 1355 304 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck020 : checkRange 1355 320 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck021 : checkRange 1355 336 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck022 : checkRange 1355 352 16 checkRestoredShort = true := by
  decide +kernel

theorem reducedRestoreCheck023 : checkRange 1355 368 16 checkRestoredShort = true := by
  decide +kernel

end Erdos197Density.Rows.ShortReductionChecks

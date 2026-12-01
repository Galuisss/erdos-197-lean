module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0180L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0180L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0180L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0180L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0180L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0180L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0180L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0180L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0180 : Walk.MaskBatch 46 [(true, 4, 100), (true, 8, 76), (true, 12, 96), (true, 16, 84)] false 46 1 0 0 1 :=
  by pack_masks Entry0180

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0001L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0001L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0001L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0001L3B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0001 : Walk.MaskBatch 4 [(true, 1, 18)] false 4 2 0 0 1 :=
  by pack_masks Entry0001

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

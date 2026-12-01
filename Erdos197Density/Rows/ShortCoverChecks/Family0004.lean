module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0004L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0004L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0004L2B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0004 : Walk.MaskBatch 5 [(true, 1, 20)] false 5 4 0 0 1 :=
  by pack_masks Entry0004

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

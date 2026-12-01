module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0016L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0016L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0016L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0016L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0016L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0016L5B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0016 : Walk.MaskBatch 12 [(true, 2, 64), (false, 4, 11)] false 12 1 0 0 1 :=
  by pack_masks Entry0016

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

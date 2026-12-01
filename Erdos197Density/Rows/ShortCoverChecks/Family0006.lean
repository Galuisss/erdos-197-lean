module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0006L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0006L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0006L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0006L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0006L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0006L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0006L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0006L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0006 : Walk.MaskBatch 15 [(true, 1, 92), (true, 2, 76), (true, 3, 72), (true, 4, 70), (false, 2, 16), (false, 8, 13)] false 15 1 0 0 1 :=
  by pack_masks Entry0006

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0008L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0008L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0008L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0008L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0008L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0008L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0008L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0008L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0008 : Walk.MaskBatch 17 [(true, 1, 104), (true, 2, 76), (true, 4, 72), (true, 8, 34), (false, 8, 13), (false, 10, 11)] false 17 1 0 0 1 :=
  by pack_masks Entry0008

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0015L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0015L0B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0015L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0015L1B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0015L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0015L2B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0015L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0015L3B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0015L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0015L4B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0015L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0015L5B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0015L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0015L6B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0015L7B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0015L7B1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0015 : Walk.MaskBatch 21 [(true, 1, 148), (true, 2, 132), (true, 4, 110), (false, 8, 19)] false 21 3 0 0 1 :=
  by pack_masks Entry0015

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

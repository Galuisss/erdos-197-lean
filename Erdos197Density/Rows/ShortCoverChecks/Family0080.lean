module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0080L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0080L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0080L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0080L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0080L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0080L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0080L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0080L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0080 : Walk.MaskBatch 40 [(true, 2, 124), (true, 4, 88), (true, 8, 84), (true, 16, 72)] false 40 1 0 0 1 :=
  by pack_masks Entry0080

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

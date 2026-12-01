module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0060L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0060L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0060L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0060L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0060L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0060L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0060L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0060L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0060 : Walk.MaskBatch 32 [(true, 2, 108), (true, 3, 172), (true, 8, 90), (true, 12, 68), (false, 8, 12), (false, 12, 16)] false 32 1 0 0 1 :=
  by pack_masks Entry0060

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

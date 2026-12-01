module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0201L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0201L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0201L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0201L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0201L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0201L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0201L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0201L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0201 : Walk.MaskBatch 59 [(true, 4, 108), (true, 8, 84), (true, 12, 92), (true, 16, 92), (true, 24, 72)] false 59 1 0 0 1 :=
  by pack_masks Entry0201

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

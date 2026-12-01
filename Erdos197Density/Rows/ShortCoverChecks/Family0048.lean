module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0048L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0048L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0048L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0048L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0048L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0048L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0048L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0048L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0048 : Walk.MaskBatch 28 [(true, 2, 100), (true, 4, 80), (true, 6, 94), (true, 8, 84), (true, 12, 62)] false 28 1 0 0 1 :=
  by pack_masks Entry0048

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

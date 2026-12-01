module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0051L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0051L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0051L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0051L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0051L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0051L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0051L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0051L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0051 : Walk.MaskBatch 29 [(true, 2, 100), (true, 4, 80), (true, 6, 88), (true, 8, 82), (true, 12, 60), (false, 24, 9)] false 29 1 0 0 1 :=
  by pack_masks Entry0051

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

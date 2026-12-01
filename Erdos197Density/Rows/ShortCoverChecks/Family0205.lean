module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0205L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0205L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0205L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0205L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0205L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0205L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0205L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0205L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0205 : Walk.MaskBatch 61 [(true, 4, 108), (true, 6, 172), (true, 12, 92), (true, 16, 100), (true, 24, 80)] false 61 1 0 0 1 :=
  by pack_masks Entry0205

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

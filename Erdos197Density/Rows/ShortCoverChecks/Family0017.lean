module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0017L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0017L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0017L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0017L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0017L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0017L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0017L6B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0017 : Walk.MaskBatch 13 [(true, 2, 72), (false, 6, 12)] false 13 1 0 0 1 :=
  by pack_masks Entry0017

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

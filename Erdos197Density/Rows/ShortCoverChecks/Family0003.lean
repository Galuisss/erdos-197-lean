module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0003L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0003L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0003L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0003L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0003L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0003L5B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0003 : Walk.MaskBatch 5 [(true, 1, 24)] false 5 3 0 0 1 :=
  by pack_masks Entry0003

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

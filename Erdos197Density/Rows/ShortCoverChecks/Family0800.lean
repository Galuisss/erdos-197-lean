module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0800L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0800L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0800L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0800L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0800L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0800L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0800L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0800L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0800 : Walk.MaskBatch 32 [(false, 24, 10)] true 32 1 0 0 1 :=
  by pack_masks Entry0800

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

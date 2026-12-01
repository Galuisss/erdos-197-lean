module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0511L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0511L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0511L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0511L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0511L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0511L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0511L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0511L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0511 : Walk.MaskBatch 26 [(false, 4, 20)] true 26 2 0 0 1 :=
  by pack_masks Entry0511

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

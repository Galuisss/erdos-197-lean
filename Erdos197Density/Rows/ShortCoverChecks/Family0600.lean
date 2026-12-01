module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0600L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0600L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0600L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0600L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0600L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0600L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0600L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0600L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0600 : Walk.MaskBatch 42 [(false, 8, 20)] true 42 2 0 0 1 :=
  by pack_masks Entry0600

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

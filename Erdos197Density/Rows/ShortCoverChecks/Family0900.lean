module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0900L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0900L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0900L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0900L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0900L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0900L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0900L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0900L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0900 : Walk.MaskBatch 45 [(false, 40, 8)] true 45 1 0 0 1 :=
  by pack_masks Entry0900

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

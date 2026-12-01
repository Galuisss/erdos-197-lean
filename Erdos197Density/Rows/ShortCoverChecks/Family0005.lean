module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0005L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0005L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0005L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0005L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0005L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0005L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0005L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0005L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0005 : Walk.MaskBatch 6 [(true, 1, 30)] false 6 4 0 0 1 :=
  by pack_masks Entry0005

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

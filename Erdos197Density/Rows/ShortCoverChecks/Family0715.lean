module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0715L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0715L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0715L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0715L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0715L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0715L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0715L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0715L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0715 : Walk.MaskBatch 40 [(false, 16, 16)] true 40 1 0 0 1 :=
  by pack_masks Entry0715

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

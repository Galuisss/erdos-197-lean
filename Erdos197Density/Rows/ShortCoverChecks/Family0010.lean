module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0010L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0010L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0010L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0010L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0010L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0010L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0010L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0010L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0010 : Walk.MaskBatch 18 [(true, 1, 120), (true, 2, 104), (true, 4, 92)] false 18 2 0 0 1 :=
  by pack_masks Entry0010

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

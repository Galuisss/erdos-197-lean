module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0007L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0007L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0007L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0007L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0007L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0007L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0007L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0007L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0007 : Walk.MaskBatch 16 [(true, 1, 108), (true, 3, 86), (false, 2, 20)] false 16 2 0 0 1 :=
  by pack_masks Entry0007

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

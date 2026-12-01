module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0061L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0061L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0061L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0061L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0061L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0061L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0061L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0061L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0061 : Walk.MaskBatch 32 [(true, 2, 128), (true, 3, 180), (true, 4, 104), (true, 8, 104), (true, 12, 84), (false, 12, 18)] false 32 2 0 0 1 :=
  by pack_masks Entry0061

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

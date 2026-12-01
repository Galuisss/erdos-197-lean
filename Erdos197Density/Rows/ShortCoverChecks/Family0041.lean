module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0041L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0041L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0041L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0041L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0041L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0041L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0041L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0041L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0041 : Walk.MaskBatch 25 [(true, 2, 88), (true, 4, 76), (true, 6, 88), (true, 12, 38), (false, 8, 13), (false, 12, 15), (false, 16, 14)] false 25 1 0 0 1 :=
  by pack_masks Entry0041

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

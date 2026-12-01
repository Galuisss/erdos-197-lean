module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0188L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0188L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0188L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0188L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0188L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0188L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0188L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0188L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0188 : Walk.MaskBatch 50 [(true, 4, 96), (true, 8, 76), (true, 12, 96), (false, 16, 14)] false 50 1 0 0 1 :=
  by pack_masks Entry0188

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

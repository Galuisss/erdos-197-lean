module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0209L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0209L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0209L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0209L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0209L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0209L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0209L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0209L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0209 : Walk.MaskBatch 63 [(true, 4, 108), (true, 6, 176), (true, 16, 100), (true, 24, 80)] false 63 1 0 0 1 :=
  by pack_masks Entry0209

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

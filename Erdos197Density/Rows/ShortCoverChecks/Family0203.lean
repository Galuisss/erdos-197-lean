module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0203L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0203L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0203L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0203L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0203L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0203L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0203L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0203L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0203 : Walk.MaskBatch 60 [(true, 4, 108), (true, 6, 164), (true, 8, 84), (true, 12, 92), (true, 16, 92), (true, 24, 72)] false 60 1 0 0 1 :=
  by pack_masks Entry0203

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

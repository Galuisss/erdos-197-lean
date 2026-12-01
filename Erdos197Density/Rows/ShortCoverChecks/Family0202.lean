module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0202L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0202L0B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0202L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0202L1B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0202L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0202L2B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0202L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0202L3B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0202L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0202L4B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0202L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0202L5B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0202L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0202L6B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0202L7B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0202L7B1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0202 : Walk.MaskBatch 59 [(true, 4, 128), (true, 8, 108), (true, 12, 110), (true, 16, 118), (true, 24, 84), (false, 48, 12)] false 59 2 0 0 1 :=
  by pack_masks Entry0202

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

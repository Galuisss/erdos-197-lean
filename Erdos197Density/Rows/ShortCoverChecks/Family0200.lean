module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0200L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0200L0B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0200L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0200L1B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0200L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0200L2B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0200L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0200L3B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0200L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0200L4B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0200L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0200L5B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0200L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0200L6B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0200L7B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0200L7B1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0200 : Walk.MaskBatch 58 [(true, 4, 132), (true, 8, 104), (true, 12, 108), (true, 16, 110), (false, 24, 19), (false, 32, 20)] false 58 2 0 0 1 :=
  by pack_masks Entry0200

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

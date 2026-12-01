module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0185L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0185L0B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0185L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0185L1B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0185L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0185L2B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0185L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0185L3B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0185L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0185L4B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0185L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0185L5B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0185L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0185L6B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0185L7B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0185L7B1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0185 : Walk.MaskBatch 48 [(true, 4, 116), (true, 8, 100), (true, 12, 118), (true, 16, 114)] false 48 2 0 0 1 :=
  by pack_masks Entry0185

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

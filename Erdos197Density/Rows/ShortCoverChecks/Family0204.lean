module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0204L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0204L0B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0204L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0204L1B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0204L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0204L2B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0204L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0204L3B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0204L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0204L4B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0204L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0204L5B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0204L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0204L6B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0204L7B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0204L7B1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0204 : Walk.MaskBatch 60 [(true, 4, 132), (true, 6, 176), (true, 8, 108), (true, 12, 112), (true, 16, 118), (true, 24, 86)] false 60 2 0 0 1 :=
  by pack_masks Entry0204

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

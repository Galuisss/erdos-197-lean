module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0012L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0012L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0012L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0012L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0012L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0012L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0012L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0012L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0012 : Walk.MaskBatch 20 [(true, 1, 132), (true, 2, 102), (true, 4, 92)] false 20 2 0 0 1 :=
  by pack_masks Entry0012

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0801L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0801L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0801L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0801L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0801L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0801L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0801L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0801L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0801 : Walk.MaskBatch 32 [(false, 24, 13)] true 32 2 0 0 1 :=
  by pack_masks Entry0801

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

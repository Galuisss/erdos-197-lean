module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0615L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0615L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0615L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0615L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0615L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0615L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0615L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0615L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0615 : Walk.MaskBatch 50 [(false, 8, 16)] true 50 1 0 0 1 :=
  by pack_masks Entry0615

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

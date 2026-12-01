module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0508L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0508L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0508L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0508L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0508L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0508L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0508L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0508L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0508 : Walk.MaskBatch 25 [(false, 4, 20)] true 25 2 0 0 1 :=
  by pack_masks Entry0508

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

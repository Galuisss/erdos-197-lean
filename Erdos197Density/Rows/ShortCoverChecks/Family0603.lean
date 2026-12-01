module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0603L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0603L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0603L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0603L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0603L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0603L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0603L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0603L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0603 : Walk.MaskBatch 44 [(false, 8, 16)] true 44 1 0 0 1 :=
  by pack_masks Entry0603

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

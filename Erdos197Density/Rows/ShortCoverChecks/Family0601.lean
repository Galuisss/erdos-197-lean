module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0601L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0601L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0601L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0601L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0601L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0601L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0601L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0601L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0601 : Walk.MaskBatch 43 [(false, 8, 16)] true 43 1 0 0 1 :=
  by pack_masks Entry0601

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

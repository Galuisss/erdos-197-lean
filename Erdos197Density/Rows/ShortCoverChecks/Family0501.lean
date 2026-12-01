module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0501L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0501L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0501L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0501L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0501L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0501L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0501L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0501L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0501 : Walk.MaskBatch 23 [(false, 4, 16)] true 23 1 0 0 1 :=
  by pack_masks Entry0501

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

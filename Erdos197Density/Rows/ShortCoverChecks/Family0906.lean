module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0906L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0906L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0906L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0906L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0906L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0906L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0906L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0906L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0906 : Walk.MaskBatch 48 [(false, 40, 8)] true 48 1 0 0 1 :=
  by pack_masks Entry0906

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

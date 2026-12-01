module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0908L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0908L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0908L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0908L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0908L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0908L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0908L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0908L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0908 : Walk.MaskBatch 49 [(false, 40, 10)] true 49 1 0 0 1 :=
  by pack_masks Entry0908

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0505L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0505L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0505L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0505L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0505L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0505L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0505L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0505L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0505 : Walk.MaskBatch 24 [(false, 4, 20)] true 24 2 0 0 1 :=
  by pack_masks Entry0505

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0911L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0911L0B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0911L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0911L1B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0911L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0911L2B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0911L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0911L3B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0911L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0911L4B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0911L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0911L5B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0911L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0911L6B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0911L7B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0911L7B1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0911 : Walk.MaskBatch 50 [(false, 40, 12)] true 50 2 0 0 1 :=
  by pack_masks Entry0911

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

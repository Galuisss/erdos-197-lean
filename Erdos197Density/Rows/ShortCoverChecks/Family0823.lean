module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0823L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0823L0B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0823L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0823L1B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0823L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0823L2B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0823L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0823L3B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0823L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0823L4B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0823L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0823L5B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0823L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0823L6B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0823L7B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0823L7B1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0823 : Walk.MaskBatch 51 [(false, 24, 20)] true 51 2 0 0 1 :=
  by pack_masks Entry0823

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

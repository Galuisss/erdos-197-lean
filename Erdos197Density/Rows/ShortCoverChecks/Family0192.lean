module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0192L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0192L0B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0192L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0192L1B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0192L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0192L2B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0192L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0192L3B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0192L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0192L4B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0192L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0192L5B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0192L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0192L6B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0192L7B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0192L7B1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0192 : Walk.MaskBatch 53 [(true, 4, 128), (true, 6, 160), (true, 8, 96), (true, 12, 112), (true, 24, 70)] false 53 2 0 0 1 :=
  by pack_masks Entry0192

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

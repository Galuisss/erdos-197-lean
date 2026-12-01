module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0206L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0206L0B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0206L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0206L1B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0206L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0206L2B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0206L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0206L3B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0206L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0206L4B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0206L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0206L5B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0206L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0206L6B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0206L7B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0206L7B1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0206 : Walk.MaskBatch 61 [(true, 4, 136), (true, 6, 184), (true, 12, 110), (true, 16, 118), (true, 24, 86)] false 61 2 0 0 1 :=
  by pack_masks Entry0206

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

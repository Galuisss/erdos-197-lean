module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0210L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0210L0B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0210L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0210L1B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0210L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0210L2B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0210L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0210L3B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0210L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0210L4B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0210L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0210L5B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0210L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0210L6B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0210L7B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0210L7B1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0210 : Walk.MaskBatch 63 [(true, 4, 136), (true, 6, 188), (true, 16, 114), (true, 24, 90)] false 63 2 0 0 1 :=
  by pack_masks Entry0210

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

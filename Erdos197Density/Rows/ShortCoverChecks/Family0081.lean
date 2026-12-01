module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0081L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0081L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0081L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0081L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0081L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0081L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0081L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0081L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0081 : Walk.MaskBatch 40 [(true, 2, 152), (true, 4, 108), (true, 8, 100), (true, 16, 86)] false 40 2 0 0 1 :=
  by pack_masks Entry0081

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

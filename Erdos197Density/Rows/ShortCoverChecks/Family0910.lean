module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0910L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0910L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0910L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0910L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0910L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0910L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0910L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0910L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0910 : Walk.MaskBatch 50 [(false, 40, 10)] true 50 1 0 0 1 :=
  by pack_masks Entry0910

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

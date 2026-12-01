module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0507L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0507L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0507L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0507L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0507L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0507L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0507L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0507L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0507 : Walk.MaskBatch 25 [(false, 4, 16)] true 25 1 0 0 1 :=
  by pack_masks Entry0507

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

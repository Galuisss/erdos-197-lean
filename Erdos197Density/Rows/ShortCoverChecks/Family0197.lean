module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0197L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0197L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0197L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0197L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0197L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0197L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0197L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0197L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0197 : Walk.MaskBatch 57 [(true, 4, 100), (true, 8, 80), (true, 12, 94), (true, 16, 84)] false 57 1 0 0 1 :=
  by pack_masks Entry0197

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

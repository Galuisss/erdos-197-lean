module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0510L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0510L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0510L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0510L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0510L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0510L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0510L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0510L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0510 : Walk.MaskBatch 26 [(false, 4, 16)] true 26 1 0 0 1 :=
  by pack_masks Entry0510

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

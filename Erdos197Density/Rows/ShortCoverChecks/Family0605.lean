module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0605L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0605L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0605L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0605L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0605L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0605L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0605L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0605L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0605 : Walk.MaskBatch 45 [(false, 8, 16)] true 45 1 0 0 1 :=
  by pack_masks Entry0605

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0625L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0625L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0625L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0625L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0625L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0625L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0625L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0625L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0625 : Walk.MaskBatch 55 [(false, 8, 16)] true 55 1 0 0 1 :=
  by pack_masks Entry0625

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

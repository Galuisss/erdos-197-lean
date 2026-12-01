module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0014L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0014L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0014L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0014L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0014L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0014L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0014L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0014L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0014 : Walk.MaskBatch 21 [(true, 1, 136), (true, 2, 108), (true, 4, 92), (true, 6, 88), (true, 8, 70), (false, 8, 17)] false 21 2 0 0 1 :=
  by pack_masks Entry0014

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0207L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0207L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0207L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0207L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0207L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0207L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0207L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0207L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0207 : Walk.MaskBatch 62 [(true, 4, 108), (true, 6, 172), (true, 16, 100), (true, 24, 80)] false 62 1 0 0 1 :=
  by pack_masks Entry0207

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

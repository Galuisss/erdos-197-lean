module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0011L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0011L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0011L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0011L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0011L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0011L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0011L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0011L7B0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0011 : Walk.MaskBatch 19 [(true, 1, 124), (true, 2, 106), (true, 4, 88), (true, 8, 54), (false, 8, 16), (false, 10, 16)] false 19 2 0 0 1 :=
  by pack_masks Entry0011

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

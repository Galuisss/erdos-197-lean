module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0189L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0189L0B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0189L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0189L1B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0189L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0189L2B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0189L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0189L3B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0189L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0189L4B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0189L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0189L5B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0189L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0189L6B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0189L7B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0189L7B1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0189 : Walk.MaskBatch 50 [(true, 4, 120), (true, 8, 96), (true, 12, 112), (false, 16, 18), (false, 24, 20)] false 50 2 0 0 1 :=
  by pack_masks Entry0189

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

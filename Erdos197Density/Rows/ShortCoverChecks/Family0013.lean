module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0013L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0013L0B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0013L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0013L1B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0013L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0013L2B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0013L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0013L3B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0013L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0013L4B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0013L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0013L5B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0013L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0013L6B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0013L7B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0013L7B1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0013 : Walk.MaskBatch 20 [(true, 1, 140), (true, 2, 124), (false, 4, 22)] false 20 3 0 0 1 :=
  by pack_masks Entry0013

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

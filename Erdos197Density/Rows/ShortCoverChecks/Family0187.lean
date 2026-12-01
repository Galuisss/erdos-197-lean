module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0187L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0187L0B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0187L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0187L1B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0187L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0187L2B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0187L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0187L3B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0187L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0187L4B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0187L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0187L5B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0187L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0187L6B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0187L7B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0187L7B1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0187 : Walk.MaskBatch 49 [(true, 4, 120), (true, 8, 100), (true, 12, 116), (true, 16, 108), (false, 32, 18)] false 49 2 0 0 1 :=
  by pack_masks Entry0187

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

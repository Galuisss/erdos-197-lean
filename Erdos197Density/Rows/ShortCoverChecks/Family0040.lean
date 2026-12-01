module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0040L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0040L0B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0040L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0040L1B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0040L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0040L2B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0040L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0040L3B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0040L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0040L4B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0040L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0040L5B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0040L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0040L6B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0040L7B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0040L7B1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0040 : Walk.MaskBatch 24 [(true, 2, 132), (true, 4, 116), (true, 6, 114), (false, 4, 23)] false 24 3 0 0 1 :=
  by pack_masks Entry0040

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

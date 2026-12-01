module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0503L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0503L0B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0503L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0503L1B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0503L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0503L2B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0503L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0503L3B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0503L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0503L4B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0503L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0503L5B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0503L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0503L6B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0503L7B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0503L7B1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0503 : Walk.MaskBatch 23 [(false, 4, 24)] true 23 3 0 0 1 :=
  by pack_masks Entry0503

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

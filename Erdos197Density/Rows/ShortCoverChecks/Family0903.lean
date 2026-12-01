module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0903L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0903L0B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0903L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0903L1B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0903L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0903L2B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0903L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0903L3B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0903L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0903L4B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0903L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0903L5B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0903L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0903L6B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0903L7B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0903L7B1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0903 : Walk.MaskBatch 46 [(false, 40, 10)] true 46 2 0 0 1 :=
  by pack_masks Entry0903

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

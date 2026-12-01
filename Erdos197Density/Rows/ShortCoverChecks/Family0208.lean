module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0208L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0208L0B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0208L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0208L1B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0208L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0208L2B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0208L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0208L3B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0208L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0208L4B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0208L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0208L5B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0208L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0208L6B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0208L7B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0208L7B1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0208 : Walk.MaskBatch 62 [(true, 4, 136), (true, 6, 184), (true, 16, 114), (true, 24, 90)] false 62 2 0 0 1 :=
  by pack_masks Entry0208

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

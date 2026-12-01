module
public import Erdos197Density.Rows.ShortCoverWalk.MaskBatch
import Erdos197Density.Rows.ShortCoverChecks.Packed0608L0B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0608L0B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0608L1B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0608L1B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0608L2B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0608L2B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0608L3B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0608L3B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0608L4B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0608L4B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0608L5B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0608L5B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0608L6B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0608L6B1
import Erdos197Density.Rows.ShortCoverChecks.Packed0608L7B0
import Erdos197Density.Rows.ShortCoverChecks.Packed0608L7B1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos197Density.Rows.ShortCover.ShortCoverChecks
public theorem family_0608 : Walk.MaskBatch 46 [(false, 8, 20)] true 46 2 0 0 1 :=
  by pack_masks Entry0608

end Erdos197Density.Rows.ShortCover.ShortCoverChecks

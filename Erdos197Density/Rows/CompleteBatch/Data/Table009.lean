module
public import Erdos197Density.Rows.CompleteBatch.Check
meta import ShortCoverLiterals
import Erdos197Density.Rows.CompleteBatch.Data.Table001

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Table009
-- Binary input SHA-256 3aaf51db6a13f60f4887f237037cf5e64042575593392e2b0b92ab80face28bb
nat_blobs "Table009.bin" [c0 : 12, c1 : 12, c2 : 12, c3 : 12, c4 : 12, c5 : 12, c6 : 12, c7 : 12, c8 : 12]
end Table009
public noncomputable def t009 : Table := ⟨92, [Table009.c0, Table009.c1, Table009.c2, Table009.c3, Table009.c4, Table009.c5, Table009.c6, Table009.c7, Table009.c8]⟩

end Erdos197Density.Rows.CompleteBatch

module
public import Erdos197Density.Rows.CompleteBatch.Check
meta import ShortCoverLiterals

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Table005
-- Binary input SHA-256 76ec3bb0599c9784f2b18eeaee0dfe06920a3531feca668bb40a978e8fc8e177
nat_blobs "Table005.bin" [c0 : 3, c1 : 3, c2 : 3, c3 : 3, c4 : 3]
end Table005
public noncomputable def t005 : Table := ⟨24, [Table005.c0, Table005.c1, Table005.c2, Table005.c3, Table005.c4]⟩

end Erdos197Density.Rows.CompleteBatch

module
public import Erdos197Density.Rows.CompleteBatch.Check
meta import ShortCoverLiterals

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Table001
-- Binary input SHA-256 dbc1b4c900ffe48d575b5da5c638040125f65db0fe3e24494b76ea986457d986
nat_blobs "Table001.bin" [c0 : 1]
end Table001
public noncomputable def t001 : Table := ⟨2, [Table001.c0]⟩

end Erdos197Density.Rows.CompleteBatch

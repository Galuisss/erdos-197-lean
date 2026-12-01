module
public import Erdos197Density.Rows.CompleteBatch.Check
meta import ShortCoverLiterals

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Table002
-- Binary input SHA-256 48a107005a3501ec9657e995985ca3f49bca7772b7817e45cc6fbf2c083733dc
nat_blobs "Table002.bin" [c0 : 1, c1 : 1]
end Table002
public noncomputable def t002 : Table := ⟨4, [Table002.c0, Table002.c1]⟩

end Erdos197Density.Rows.CompleteBatch

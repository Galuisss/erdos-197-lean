module
public import Erdos197Density.Rows.CompleteBatch.Check
meta import ShortCoverLiterals

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Table003
-- Binary input SHA-256 473cb96c5b4b0fd5557add6b4fb3bdc68d66f8bb3db82421f22692bfb1275bc8
nat_blobs "Table003.bin" [c0 : 1, c1 : 1, c2 : 1]
end Table003
public noncomputable def t003 : Table := ⟨8, [Table003.c0, Table003.c1, Table003.c2]⟩

end Erdos197Density.Rows.CompleteBatch

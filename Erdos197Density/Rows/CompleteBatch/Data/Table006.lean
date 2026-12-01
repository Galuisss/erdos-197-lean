module
public import Erdos197Density.Rows.CompleteBatch.Check
meta import ShortCoverLiterals

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Table006
-- Binary input SHA-256 230a0176949734bdfcc5adf2f26030bc07176b8e66c5c8827b3fe5d90ba22179
nat_blobs "Table006.bin" [c0 : 5, c1 : 5, c2 : 5, c3 : 5, c4 : 5, c5 : 5]
end Table006
public noncomputable def t006 : Table := ⟨40, [Table006.c0, Table006.c1, Table006.c2, Table006.c3, Table006.c4, Table006.c5]⟩

end Erdos197Density.Rows.CompleteBatch

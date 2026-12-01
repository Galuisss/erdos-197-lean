module
public import Erdos197Density.Rows.CompleteBatch.Check
meta import ShortCoverLiterals

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Table007
-- Binary input SHA-256 a4e35d97b0bde026d4ee41a2cd0b8f06961a07bad69496535f3f807f3c2797eb
nat_blobs "Table007.bin" [c0 : 7, c1 : 7, c2 : 7, c3 : 7, c4 : 7, c5 : 7, c6 : 7]
end Table007
public noncomputable def t007 : Table := ⟨52, [Table007.c0, Table007.c1, Table007.c2, Table007.c3, Table007.c4, Table007.c5, Table007.c6]⟩

end Erdos197Density.Rows.CompleteBatch

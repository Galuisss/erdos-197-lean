module
public import Erdos197Density.Rows.CompleteBatch.Check
meta import ShortCoverLiterals

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Table008
-- Binary input SHA-256 4c93824fa4670f96ce9c19c58d3805d419e56dd17afed2999737659a21049551
nat_blobs "Table008.bin" [c0 : 9, c1 : 9, c2 : 9, c3 : 9, c4 : 9, c5 : 9, c6 : 9, c7 : 9]
end Table008
public noncomputable def t008 : Table := ⟨72, [Table008.c0, Table008.c1, Table008.c2, Table008.c3, Table008.c4, Table008.c5, Table008.c6, Table008.c7]⟩

end Erdos197Density.Rows.CompleteBatch

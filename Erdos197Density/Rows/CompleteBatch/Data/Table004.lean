module
public import Erdos197Density.Rows.CompleteBatch.Check
meta import ShortCoverLiterals

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Table004
-- Binary input SHA-256 4700a71a7d60c9874aa1c61d749d9615201ccef21f3efbadd583ada2a2759c3c
nat_blobs "Table004.bin" [c0 : 2, c1 : 2, c2 : 2, c3 : 2]
end Table004
public noncomputable def t004 : Table := ⟨14, [Table004.c0, Table004.c1, Table004.c2, Table004.c3]⟩

end Erdos197Density.Rows.CompleteBatch

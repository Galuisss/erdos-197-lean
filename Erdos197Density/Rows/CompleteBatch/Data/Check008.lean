module
public import Erdos197Density.Rows.CompleteBatch.Data.Table008
import all Erdos197Density.Rows.CompleteBatch.Data.Table008
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table007
import all Erdos197Density.Rows.CompleteBatch.Data.Table007

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check008
-- Binary input SHA-256 3a50b65713de3caec7c3208f5a2a5f5416b935bb4efccda0d8f39e4a3b87cabf
nat_blobs "Check008.bin" [keep0 : 7, m0_1 : 7, m0_2 : 7, m0_4 : 7, m0_8 : 7, m0_16 : 7, keep1 : 7, m1_1 : 7, m1_2 : 7, m1_4 : 7, m1_8 : 7, m1_16 : 7]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨1, 2, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨1, 2, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩]⟩
public theorem link : Link 7 t007 t008 := ⟨36, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 1, 44), (true, 2, 40), (false, 2, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t008 8 joint q u) = true := by decide +kernel
end Check008

end Erdos197Density.Rows.CompleteBatch

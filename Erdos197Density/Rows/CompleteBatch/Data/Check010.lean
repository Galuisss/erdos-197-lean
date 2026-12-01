module
public import Erdos197Density.Rows.CompleteBatch.Data.Table010
import all Erdos197Density.Rows.CompleteBatch.Data.Table010
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table009
import all Erdos197Density.Rows.CompleteBatch.Data.Table009
import Erdos197Density.Rows.CompleteBatch.Data.Check002

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check010
-- Binary input SHA-256 5f154e145edb947a83d136d10505809e44371a2150d6295ead0d32acbeac3f5e
nat_blobs "Check010.bin" [keep0 : 12, m0_1 : 12, m0_2 : 12, m0_8 : 12, m0_16 : 12, keep1 : 12, m1_1 : 12, m1_2 : 12, m1_8 : 12, m1_16 : 12]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨1, 2, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨1, 2, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩]⟩
public theorem link : Link 9 t009 t010 := ⟨66, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 1, 52), (true, 2, 40), (true, 3, 44), (false, 2, 8), (false, 4, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t010 10 joint q u) = true := by decide +kernel
end Check010

end Erdos197Density.Rows.CompleteBatch

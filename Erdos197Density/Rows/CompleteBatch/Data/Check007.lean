module
public import Erdos197Density.Rows.CompleteBatch.Data.Table007
import all Erdos197Density.Rows.CompleteBatch.Data.Table007
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table006
import all Erdos197Density.Rows.CompleteBatch.Data.Table006

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check007
-- Binary input SHA-256 160f6695e1d1a523099cd97660be736390c7e9d93f3d2cee96183542854f520b
nat_blobs "Check007.bin" [keep0 : 5, m0_1 : 5, m0_2 : 5, m0_4 : 5, m0_8 : 5, keep1 : 5, m1_1 : 5, m1_2 : 5, m1_4 : 5, m1_8 : 5]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨0, 2, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨0, 2, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩]⟩
public theorem link : Link 6 t006 t007 := ⟨26, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 1, 36), (true, 2, 32), (false, 2, 6)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t007 7 joint q u) = true := by decide +kernel
end Check007

end Erdos197Density.Rows.CompleteBatch

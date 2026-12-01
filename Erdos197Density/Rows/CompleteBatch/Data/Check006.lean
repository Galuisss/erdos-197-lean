module
public import Erdos197Density.Rows.CompleteBatch.Data.Table006
import all Erdos197Density.Rows.CompleteBatch.Data.Table006
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table005
import all Erdos197Density.Rows.CompleteBatch.Data.Table005

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check006
-- Binary input SHA-256 44598f1d77918eb689a3bbc39dab07f098a01936f5692d54158ee4dc5b442c98
nat_blobs "Check006.bin" [keep0 : 3, m0_1 : 3, m0_2 : 3, m0_4 : 3, keep1 : 3, m1_1 : 3, m1_4 : 3]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m1_1⟩, ⟨4, m1_4⟩]⟩
public theorem link : Link 5 t005 t006 := ⟨20, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 1, 32), (false, 2, 6)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t006 6 joint q u) = true := by decide +kernel
end Check006

end Erdos197Density.Rows.CompleteBatch

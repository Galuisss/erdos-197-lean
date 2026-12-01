module
public import Erdos197Density.Rows.CompleteBatch.Data.Table004
import all Erdos197Density.Rows.CompleteBatch.Data.Table004
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table003
import all Erdos197Density.Rows.CompleteBatch.Data.Table003

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check004
-- Binary input SHA-256 b231c37354789e72e61a57db0d46663f3909490ecd06f3db4a78578740fd1c68
nat_blobs "Check004.bin" [keep0 : 1, m0_1 : 1, keep1 : 1, m1_1 : 1]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩]⟩
public theorem link : Link 3 t003 t004 := ⟨7, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 1, 20)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t004 4 joint q u) = true := by decide +kernel
end Check004

end Erdos197Density.Rows.CompleteBatch

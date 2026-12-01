module
public import Erdos197Density.Rows.CompleteBatch.Data.Table005
import all Erdos197Density.Rows.CompleteBatch.Data.Table005
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table004
import all Erdos197Density.Rows.CompleteBatch.Data.Table004

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check005
-- Binary input SHA-256 cfe3ac60791a2cfd15f0612512600c062869cfa0b029f533b008353965fd6eb2
nat_blobs "Check005.bin" [keep0 : 2, m0_2 : 2, keep1 : 2, m1_2 : 2]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 5, unpackEdges 3 0x30401020100⟩], [⟨2, m0_2⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 5, unpackEdges 3 0x30401020100⟩], [⟨2, m1_2⟩]⟩
public theorem link : Link 4 t004 t005 := ⟨12, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 1, 24), (false, 2, 4)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t005 5 joint q u) = true := by decide +kernel
end Check005

end Erdos197Density.Rows.CompleteBatch

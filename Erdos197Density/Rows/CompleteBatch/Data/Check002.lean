module
public import Erdos197Density.Rows.CompleteBatch.Data.Table002
import all Erdos197Density.Rows.CompleteBatch.Data.Table002
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table001
import all Erdos197Density.Rows.CompleteBatch.Data.Table001

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check002
-- Binary input SHA-256 8655173af1ec080de2dae0c6d0a7a2da5ade8b2cf8117645da18b90aaefd0ee2
nat_blobs "Check002.bin" [keep0 : 1, keep1 : 1]
private noncomputable def half0 : Half := ⟨keep0, [], []⟩
private noncomputable def half1 : Half := ⟨keep1, [], []⟩
public theorem link : Link 1 t001 t002 := ⟨2, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := []
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t002 2 joint q u) = true := by decide +kernel
end Check002

end Erdos197Density.Rows.CompleteBatch

module
public import Erdos197Density.Rows.CompleteBatch.Data.Table003
import all Erdos197Density.Rows.CompleteBatch.Data.Table003
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table002
import all Erdos197Density.Rows.CompleteBatch.Data.Table002

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check003
-- Binary input SHA-256 22b41171273d13ac2bdb0b9625214fb5af003bc49fea9e848491ba5b90fdae77
nat_blobs "Check003.bin" [keep0 : 1, keep1 : 1]
private noncomputable def half0 : Half := ⟨keep0, [], []⟩
private noncomputable def half1 : Half := ⟨keep1, [], []⟩
public theorem link : Link 2 t002 t003 := ⟨4, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := []
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t003 3 joint q u) = true := by decide +kernel
end Check003

end Erdos197Density.Rows.CompleteBatch

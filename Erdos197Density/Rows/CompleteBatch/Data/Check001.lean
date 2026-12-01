module
public import Erdos197Density.Rows.CompleteBatch.Data.Table001
import all Erdos197Density.Rows.CompleteBatch.Data.Table001
meta import ShortCoverLiterals

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check001
-- Binary input SHA-256 9dcf97a184f32623d11a73124ceb99a5709b083721e878a16d78f596718ba7b2
nat_blobs "Check001.bin" [keep0 : 1, keep1 : 1]
private noncomputable def half0 : Half := ⟨keep0, [], []⟩
private noncomputable def half1 : Half := ⟨keep1, [], []⟩
public theorem link : Link 0 (⟨1, []⟩ : Table) t001 := ⟨1, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := []
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t001 1 joint q u) = true := by decide +kernel
end Check001

end Erdos197Density.Rows.CompleteBatch

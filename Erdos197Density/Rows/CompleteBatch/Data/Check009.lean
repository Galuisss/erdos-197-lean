module
public import Erdos197Density.Rows.CompleteBatch.Data.Table009
import all Erdos197Density.Rows.CompleteBatch.Data.Table009
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table008
import all Erdos197Density.Rows.CompleteBatch.Data.Table008
import Erdos197Density.Rows.CompleteBatch.Data.Check001

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check009
-- Binary input SHA-256 af2082ef5d06bf0357afa59196debc470a5bc13d7dbda902882249e69f4f5919
nat_blobs "Check009.bin" [keep0 : 9, m0_2 : 9, m0_4 : 9, m0_8 : 9, m0_16 : 9, keep1 : 9, m1_2 : 9, m1_4 : 9, m1_8 : 9, m1_16 : 9]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨0, 2, 5, unpackEdges 3 0x30401020100⟩], [⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨0, 2, 5, unpackEdges 3 0x30401020100⟩], [⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩]⟩
public theorem link : Link 8 t008 t009 := ⟨46, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 1, 48), (true, 2, 32), (true, 4, 20), (false, 2, 8), (false, 4, 6)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t009 9 joint q u) = true := by decide +kernel
end Check009

end Erdos197Density.Rows.CompleteBatch

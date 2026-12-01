module
public import Erdos197Density.Rows.CompleteBatch.Data.Table012
import all Erdos197Density.Rows.CompleteBatch.Data.Table012
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table011
import all Erdos197Density.Rows.CompleteBatch.Data.Table011
import Erdos197Density.Rows.CompleteBatch.Data.Check004

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check012
-- Binary input SHA-256 df01fa8304b32fce729f7cb3ebbbcc547477af388902c37b9d5203af8437135b
nat_blobs "Check012.bin" [keep0 : 22, m0_1 : 22, m0_2 : 22, m0_4 : 22, m0_8 : 22, m0_16 : 22, m0_32 : 22, keep1 : 22, m1_1 : 22, m1_2 : 22, m1_4 : 22, m1_8 : 22, m1_16 : 22, m1_32 : 22]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 12, unpackEdges 12 0xb0601060b080b0a090a0708050605040304030201020100⟩, ⟨1, 2, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 12, unpackEdges 12 0xb0601060b080b0a090a0708050605040304030201020100⟩, ⟨1, 2, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩]⟩
public theorem link : Link 11 t011 t012 := ⟨114, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 1, 64), (true, 2, 44), (true, 3, 52), (true, 6, 20), (false, 2, 10), (false, 4, 8), (false, 6, 10)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t012 12 joint q u) = true := by decide +kernel
end Check012

end Erdos197Density.Rows.CompleteBatch

module
public import Erdos197Density.Rows.CompleteBatch.Data.Table011
import all Erdos197Density.Rows.CompleteBatch.Data.Table011
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table010
import all Erdos197Density.Rows.CompleteBatch.Data.Table010
import Erdos197Density.Rows.CompleteBatch.Data.Check003

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check011
-- Binary input SHA-256 b8b61f78699ef8c37e46fd9f718a5e1d91bb7bbdc87cf62e559572847106c850
nat_blobs "Check011.bin" [keep0 : 17, m0_1 : 17, m0_2 : 17, m0_4 : 17, m0_8 : 17, m0_16 : 17, m0_32 : 17, keep1 : 17, m1_1 : 17, m1_2 : 17, m1_4 : 17, m1_8 : 17, m1_16 : 17, m1_32 : 17]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 11, unpackEdges 12 0x50a0500070a090a09080706050605040304030201020100⟩, ⟨0, 2, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 11, unpackEdges 12 0x50a0500070a090a09080706050605040304030201020100⟩, ⟨0, 2, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩]⟩
public theorem link : Link 10 t010 t011 := ⟨86, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 1, 60), (true, 2, 40), (true, 3, 44), (false, 2, 10), (false, 4, 8), (false, 6, 8), (true, 6, 16)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t011 11 joint q u) = true := by decide +kernel
end Check011

end Erdos197Density.Rows.CompleteBatch

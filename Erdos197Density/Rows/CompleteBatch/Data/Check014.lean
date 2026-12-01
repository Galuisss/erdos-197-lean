module
public import Erdos197Density.Rows.CompleteBatch.Data.Table014
import all Erdos197Density.Rows.CompleteBatch.Data.Table014
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table013
import all Erdos197Density.Rows.CompleteBatch.Data.Table013
import Erdos197Density.Rows.CompleteBatch.Data.Check006

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check014
-- Binary input SHA-256 08a14668c3e5fe54f78d9901ab15f2335f0a619ef31feab977f3231d1009466a
nat_blobs "Check014.bin" [keep0 : 32, m0_1 : 32, m0_2 : 32, m0_4 : 32, m0_8 : 32, m0_16 : 32, m0_32 : 32, m0_64 : 32, keep1 : 32, m1_1 : 32, m1_2 : 32, m1_4 : 32, m1_8 : 32, m1_16 : 32, m1_32 : 32, m1_64 : 32]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 14, unpackEdges 14 0xd0803080d0a0d0c0b0c090a07080706050605040304030201020100⟩, ⟨1, 2, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨1, 4, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 14, unpackEdges 14 0xd0803080d0a0d0c0b0c090a07080706050605040304030201020100⟩, ⟨1, 2, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨1, 4, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩]⟩
public theorem link : Link 13 t013 t014 := ⟨147, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 1, 76), (true, 2, 48), (true, 3, 60), (true, 4, 64), (false, 2, 12), (false, 4, 8), (false, 6, 12)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t014 14 joint q u) = true := by decide +kernel
end Check014

end Erdos197Density.Rows.CompleteBatch

module
public import Erdos197Density.Rows.CompleteBatch.Data.Table027
import all Erdos197Density.Rows.CompleteBatch.Data.Table027
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table026
import all Erdos197Density.Rows.CompleteBatch.Data.Table026
import Erdos197Density.Rows.CompleteBatch.Data.Check019

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check027
-- Binary input SHA-256 db1260bfae87e79a7b2874f9b541ce4427c94cde45453381baacd8bb42e7e75d
nat_blobs "Check027.bin" [keep0 : 165, m0_1 : 165, m0_2 : 165, m0_4 : 165, m0_8 : 165, m0_16 : 165, m0_32 : 165, m0_64 : 165, m0_128 : 165, m0_256 : 165, m0_512 : 165, keep1 : 165, m1_1 : 165, m1_2 : 165, m1_4 : 165, m1_8 : 165, m1_16 : 165, m1_32 : 165, m1_64 : 165, m1_128 : 165, m1_256 : 165, m1_512 : 165]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 27, unpackEdges 27 0xd1a0d000f1a0f04111a1108131a151a171a191a191817161514131211100f0e0d0c0b0a090a09080706050605040304030201020100⟩, ⟨0, 2, 14, unpackEdges 14 0xd0803080d0a0d0c0b0c090a07080706050605040304030201020100⟩, ⟨2, 4, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨2, 8, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 27, unpackEdges 27 0xd1a0d000f1a0f04111a1108131a151a171a191a191817161514131211100f0e0d0c0b0a090a09080706050605040304030201020100⟩, ⟨0, 2, 14, unpackEdges 14 0xd0803080d0a0d0c0b0c090a07080706050605040304030201020100⟩, ⟨2, 4, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨2, 8, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩]⟩
public theorem link : Link 26 t026 t027 := ⟨690, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 2, 76), (true, 3, 136), (true, 4, 48), (true, 6, 68), (true, 12, 44), (false, 4, 12), (false, 8, 8), (false, 12, 12), (false, 16, 12), (false, 20, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t027 27 joint q u) = true := by decide +kernel
end Check027

end Erdos197Density.Rows.CompleteBatch

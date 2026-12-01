module
public import Erdos197Density.Rows.CompleteBatch.Data.Table030
import all Erdos197Density.Rows.CompleteBatch.Data.Table030
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table029
import all Erdos197Density.Rows.CompleteBatch.Data.Table029
import Erdos197Density.Rows.CompleteBatch.Data.Check022

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check030
-- Binary input SHA-256 a443b26974433b8b5593903ad195f70b558adfeaefd755b7c5d90c0f16722538
nat_blobs "Check030.bin" [keep0 : 195, m0_1 : 195, m0_2 : 195, m0_4 : 195, m0_8 : 195, m0_16 : 195, m0_32 : 195, m0_64 : 195, m0_128 : 195, m0_256 : 195, m0_512 : 195, keep1 : 195, m1_1 : 195, m1_2 : 195, m1_4 : 195, m1_8 : 195, m1_16 : 195, m1_32 : 195, m1_64 : 195, m1_128 : 195, m1_256 : 195, m1_512 : 195]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 30, unpackEdges 27 0x1d1003101d1207121d141d161d181d1a1d1c1b1c191a17181516131411120f100d0e0b0c090a07080706050605040304030201020100⟩, ⟨1, 2, 15, unpackEdges 17 0x70e0700090e09040b0e0d0e0d0c0b0a090807080706050605040304030201020100⟩, ⟨1, 4, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨5, 8, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 30, unpackEdges 27 0x1d1003101d1207121d141d161d181d1a1d1c1b1c191a17181516131411120f100d0e0b0c090a07080706050605040304030201020100⟩, ⟨1, 2, 15, unpackEdges 17 0x70e0700090e09040b0e0d0e0d0c0b0a090807080706050605040304030201020100⟩, ⟨1, 4, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨5, 8, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩]⟩
public theorem link : Link 29 t029 t030 := ⟨826, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 2, 84), (true, 3, 152), (true, 4, 48), (true, 6, 72), (true, 8, 64), (true, 12, 52), (false, 4, 14), (false, 8, 8), (false, 12, 10), (false, 16, 12), (false, 20, 10), (false, 24, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t030 30 joint q u) = true := by decide +kernel
end Check030

end Erdos197Density.Rows.CompleteBatch

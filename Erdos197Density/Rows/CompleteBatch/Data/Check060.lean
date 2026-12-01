module
public import Erdos197Density.Rows.CompleteBatch.Data.Table060
import all Erdos197Density.Rows.CompleteBatch.Data.Table060
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table059
import all Erdos197Density.Rows.CompleteBatch.Data.Table059
import Erdos197Density.Rows.CompleteBatch.Data.Check052

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check060
-- Binary input SHA-256 46bddefd4c208496673febb845dd2738fe39efce213e216ad2285225fbe307ee
nat_blobs "Check060.bin" [keep0 : 976, m0_1 : 976, m0_2 : 976, m0_4 : 976, m0_8 : 976, m0_16 : 976, m0_32 : 976, m0_64 : 976, m0_128 : 976, m0_256 : 976, m0_512 : 976, m0_1024 : 976, m0_2048 : 976, keep1 : 976, m1_1 : 976, m1_2 : 976, m1_4 : 976, m1_8 : 976, m1_16 : 976, m1_32 : 976, m1_64 : 976, m1_128 : 976, m1_256 : 976, m1_512 : 976, m1_1024 : 976, m1_2048 : 976]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 60, unpackEdges 51 0x3b1e011e3b2005203b2209223b240d243b2611263b283b2a3b2c3b2e3b303b323b343b363b383b3a393a37383536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 30, unpackEdges 27 0x1d1003101d1207121d141d161d181d1a1d1c1b1c191a17181516131411120f100d0e0b0c090a07080706050605040304030201020100⟩, ⟨3, 4, 15, unpackEdges 17 0x70e0700090e09040b0e0d0e0d0c0b0a090807080706050605040304030201020100⟩, ⟨3, 8, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨11, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 60, unpackEdges 51 0x3b1e011e3b2005203b2209223b240d243b2611263b283b2a3b2c3b2e3b303b323b343b363b383b3a393a37383536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 30, unpackEdges 27 0x1d1003101d1207121d141d161d181d1a1d1c1b1c191a17181516131411120f100d0e0b0c090a07080706050605040304030201020100⟩, ⟨3, 4, 15, unpackEdges 17 0x70e0700090e09040b0e0d0e0d0c0b0a090807080706050605040304030201020100⟩, ⟨3, 8, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨11, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩]⟩
public theorem link : Link 59 t059 t060 := ⟨4014, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 84), (true, 6, 152), (true, 8, 48), (true, 12, 72), (true, 16, 64), (true, 24, 52), (false, 8, 14), (false, 16, 8), (false, 24, 10), (false, 32, 12), (false, 40, 10), (false, 48, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t060 60 joint q u) = true := by decide +kernel
end Check060

end Erdos197Density.Rows.CompleteBatch

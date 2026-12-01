module
public import Erdos197Density.Rows.CompleteBatch.Data.Table062
import all Erdos197Density.Rows.CompleteBatch.Data.Table062
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table061
import all Erdos197Density.Rows.CompleteBatch.Data.Table061
import Erdos197Density.Rows.CompleteBatch.Data.Check054

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check062
-- Binary input SHA-256 d2e5b6d5fcb372bf025f571fcdd3cd8418f70c00e63cf715e586a29977b2c013
nat_blobs "Check062.bin" [keep0 : 1039, m0_1 : 1039, m0_2 : 1039, m0_4 : 1039, m0_8 : 1039, m0_16 : 1039, m0_32 : 1039, m0_64 : 1039, m0_128 : 1039, m0_256 : 1039, m0_512 : 1039, m0_1024 : 1039, m0_2048 : 1039, keep1 : 1039, m1_1 : 1039, m1_2 : 1039, m1_4 : 1039, m1_8 : 1039, m1_16 : 1039, m1_32 : 1039, m1_64 : 1039, m1_128 : 1039, m1_256 : 1039, m1_512 : 1039, m1_1024 : 1039, m1_2048 : 1039]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 62, unpackEdges 52 0x3d2003203d2207223d240b243d260f263d2813283d2a3d2c3d2e3d303d323d343d363d383d3a3d3c3b3c393a37383536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 31, unpackEdges 29 0xf1e0f00111e1104131e1308151e171e191e1b1e1d1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨1, 4, 16, unpackEdges 15 0xf0801080f0a0f0c0f0e0d0e0b0c090a0708070605060304030201020100⟩, ⟨5, 8, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨13, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 62, unpackEdges 52 0x3d2003203d2207223d240b243d260f263d2813283d2a3d2c3d2e3d303d323d343d363d383d3a3d3c3b3c393a37383536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 31, unpackEdges 29 0xf1e0f00111e1104131e1308151e171e191e1b1e1d1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨1, 4, 16, unpackEdges 15 0xf0801080f0a0f0c0f0e0d0e0b0c090a0708070605060304030201020100⟩, ⟨5, 8, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨13, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩]⟩
public theorem link : Link 61 t061 t062 := ⟨4310, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 88), (true, 6, 160), (true, 16, 64), (true, 24, 52), (false, 8, 14), (false, 16, 8), (false, 24, 10), (false, 32, 12), (false, 40, 10), (false, 48, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t062 62 joint q u) = true := by decide +kernel
end Check062

end Erdos197Density.Rows.CompleteBatch

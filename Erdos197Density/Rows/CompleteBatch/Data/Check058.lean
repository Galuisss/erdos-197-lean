module
public import Erdos197Density.Rows.CompleteBatch.Data.Table058
import all Erdos197Density.Rows.CompleteBatch.Data.Table058
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table057
import all Erdos197Density.Rows.CompleteBatch.Data.Table057
import Erdos197Density.Rows.CompleteBatch.Data.Check050

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check058
-- Binary input SHA-256 2a324b40d0a157c74170d1de97e776f1b6f3d968830f66d97fb38acb8695ad39
nat_blobs "Check058.bin" [keep0 : 928, m0_1 : 928, m0_2 : 928, m0_4 : 928, m0_8 : 928, m0_16 : 928, m0_32 : 928, m0_64 : 928, m0_128 : 928, m0_256 : 928, m0_512 : 928, m0_1024 : 928, m0_2048 : 928, keep1 : 928, m1_1 : 928, m1_2 : 928, m1_4 : 928, m1_8 : 928, m1_16 : 928, m1_32 : 928, m1_64 : 928, m1_128 : 928, m1_256 : 928, m1_512 : 928, m1_1024 : 928, m1_2048 : 928]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 58, unpackEdges 48 0x391e031e3920072039220b2239240f2439263928392a392c392e3930393239343936393837383536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 29, unpackEdges 26 0xf1c0f02111c1106131c151c171c191c1b1c1b1a191817161514131211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨1, 4, 15, unpackEdges 17 0x70e0700090e09040b0e0d0e0d0c0b0a090807080706050605040304030201020100⟩, ⟨1, 8, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨9, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 58, unpackEdges 48 0x391e031e3920072039220b2239240f2439263928392a392c392e3930393239343936393837383536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 29, unpackEdges 26 0xf1c0f02111c1106131c151c171c191c1b1c1b1a191817161514131211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨1, 4, 15, unpackEdges 17 0x70e0700090e09040b0e0d0e0d0c0b0a090807080706050605040304030201020100⟩, ⟨1, 8, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨9, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩]⟩
public theorem link : Link 57 t057 t058 := ⟨3803, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 84), (true, 8, 48), (true, 12, 80), (true, 16, 64), (false, 8, 14), (false, 16, 8), (false, 24, 12), (false, 32, 12), (false, 40, 10), (false, 48, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t058 58 joint q u) = true := by decide +kernel
end Check058

end Erdos197Density.Rows.CompleteBatch

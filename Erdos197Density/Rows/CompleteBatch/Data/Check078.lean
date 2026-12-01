module
public import Erdos197Density.Rows.CompleteBatch.Data.Table078
import all Erdos197Density.Rows.CompleteBatch.Data.Table078
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table077
import all Erdos197Density.Rows.CompleteBatch.Data.Table077
import Erdos197Density.Rows.CompleteBatch.Data.Check070

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check078
-- Binary input SHA-256 3f7ce019679791fa9ead6a1d3e4589107d1af4fcf66a5bd6251c4221a7d5e939
nat_blobs "Check078.bin" [keep0 : 1893, m0_1 : 1893, m0_2 : 1893, m0_4 : 1893, m0_8 : 1893, m0_16 : 1893, m0_32 : 1893, m0_64 : 1893, m0_128 : 1893, m0_256 : 1893, m0_512 : 1893, m0_1024 : 1893, m0_2048 : 1893, m0_4096 : 1893, keep1 : 1893, m1_1 : 1893, m1_2 : 1893, m1_4 : 1893, m1_8 : 1893, m1_16 : 1893, m1_32 : 1893, m1_64 : 1893, m1_128 : 1893, m1_256 : 1893, m1_512 : 1893, m1_1024 : 1893, m1_2048 : 1893, m1_4096 : 1893]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 78, unpackEdges 65 0x4d2803284d2a072a4d2c0b2c4d2e0f2e4d3013304d3217324d344d364d384d3a4d3c4d3e4d404d424d444d464d484d4a4d4c4b4c494a47484546434441423f403d3e3b3c393a37383536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 39, unpackEdges 34 0x1326130015261504172617081926190c1b261d261f262126232625262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨1, 4, 20, unpackEdges 19 0x130a010a130c050c130e1310131211120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨5, 8, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨13, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩, ⟨4096, m0_4096⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 78, unpackEdges 65 0x4d2803284d2a072a4d2c0b2c4d2e0f2e4d3013304d3217324d344d364d384d3a4d3c4d3e4d404d424d444d464d484d4a4d4c4b4c494a47484546434441423f403d3e3b3c393a37383536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 39, unpackEdges 34 0x1326130015261504172617081926190c1b261d261f262126232625262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨1, 4, 20, unpackEdges 19 0x130a010a130c050c130e1310131211120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨5, 8, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨13, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩, ⟨4096, m1_4096⟩]⟩
public theorem link : Link 77 t077 t078 := ⟨7908, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 112), (false, 16, 8), (false, 32, 12), (false, 64, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t078 78 joint q u) = true := by decide +kernel
end Check078

end Erdos197Density.Rows.CompleteBatch

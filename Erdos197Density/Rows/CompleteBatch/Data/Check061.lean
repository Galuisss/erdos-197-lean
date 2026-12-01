module
public import Erdos197Density.Rows.CompleteBatch.Data.Table061
import all Erdos197Density.Rows.CompleteBatch.Data.Table061
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table060
import all Erdos197Density.Rows.CompleteBatch.Data.Table060
import Erdos197Density.Rows.CompleteBatch.Data.Check053

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check061
-- Binary input SHA-256 2373a7bb6426a950ed647ba6dccbca898460348a84c6e945c12e2b8c5a65f237
nat_blobs "Check061.bin" [keep0 : 1004, m0_1 : 1004, m0_2 : 1004, m0_4 : 1004, m0_8 : 1004, m0_16 : 1004, m0_32 : 1004, m0_64 : 1004, m0_128 : 1004, m0_256 : 1004, m0_512 : 1004, m0_1024 : 1004, m0_2048 : 1004, keep1 : 1004, m1_1 : 1004, m1_2 : 1004, m1_4 : 1004, m1_8 : 1004, m1_16 : 1004, m1_32 : 1004, m1_64 : 1004, m1_128 : 1004, m1_256 : 1004, m1_512 : 1004, m1_1024 : 1004, m1_2048 : 1004]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 61, unpackEdges 51 0x1f3c1f02213c2106233c230a253c250e273c2712293c2b3c2d3c2f3c313c333c353c373c393c3b3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 31, unpackEdges 29 0xf1e0f00111e1104131e1308151e171e191e1b1e1d1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨0, 4, 16, unpackEdges 15 0xf0801080f0a0f0c0f0e0d0e0b0c090a0708070605060304030201020100⟩, ⟨4, 8, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨12, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 61, unpackEdges 51 0x1f3c1f02213c2106233c230a253c250e273c2712293c2b3c2d3c2f3c313c333c353c373c393c3b3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 31, unpackEdges 29 0xf1e0f00111e1104131e1308151e171e191e1b1e1d1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨0, 4, 16, unpackEdges 15 0xf0801080f0a0f0c0f0e0d0e0b0c090a0708070605060304030201020100⟩, ⟨4, 8, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨12, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩]⟩
public theorem link : Link 60 t060 t061 := ⟨4154, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 88), (true, 6, 160), (true, 12, 72), (true, 16, 64), (true, 24, 52), (false, 8, 14), (false, 16, 8), (false, 24, 10), (false, 32, 12), (false, 40, 10), (false, 48, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t061 61 joint q u) = true := by decide +kernel
end Check061

end Erdos197Density.Rows.CompleteBatch

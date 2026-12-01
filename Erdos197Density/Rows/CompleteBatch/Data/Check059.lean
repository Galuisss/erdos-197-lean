module
public import Erdos197Density.Rows.CompleteBatch.Data.Table059
import all Erdos197Density.Rows.CompleteBatch.Data.Table059
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table058
import all Erdos197Density.Rows.CompleteBatch.Data.Table058
import Erdos197Density.Rows.CompleteBatch.Data.Check051

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check059
-- Binary input SHA-256 578581a1a64302dc05748fbfc12ab57272a3230c4e2acbb4c8f0e6f92c96f79b
nat_blobs "Check059.bin" [keep0 : 951, m0_1 : 951, m0_2 : 951, m0_4 : 951, m0_8 : 951, m0_16 : 951, m0_32 : 951, m0_64 : 951, m0_128 : 951, m0_256 : 951, m0_512 : 951, m0_1024 : 951, m0_2048 : 951, keep1 : 951, m1_1 : 951, m1_2 : 951, m1_4 : 951, m1_8 : 951, m1_16 : 951, m1_32 : 951, m1_64 : 951, m1_128 : 951, m1_256 : 951, m1_512 : 951, m1_1024 : 951, m1_2048 : 951]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 59, unpackEdges 50 0x1d3a1d001f3a1f04213a2108233a230c253a2510273a293a2b3a2d3a2f3a313a333a353a373a393a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 30, unpackEdges 27 0x1d1003101d1207121d141d161d181d1a1d1c1b1c191a17181516131411120f100d0e0b0c090a07080706050605040304030201020100⟩, ⟨2, 4, 15, unpackEdges 17 0x70e0700090e09040b0e0d0e0d0c0b0a090807080706050605040304030201020100⟩, ⟨2, 8, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨10, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 59, unpackEdges 50 0x1d3a1d001f3a1f04213a2108233a230c253a2510273a293a2b3a2d3a2f3a313a333a353a373a393a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 30, unpackEdges 27 0x1d1003101d1207121d141d161d181d1a1d1c1b1c191a17181516131411120f100d0e0b0c090a07080706050605040304030201020100⟩, ⟨2, 4, 15, unpackEdges 17 0x70e0700090e09040b0e0d0e0d0c0b0a090807080706050605040304030201020100⟩, ⟨2, 8, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨10, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩]⟩
public theorem link : Link 58 t058 t059 := ⟨3902, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 84), (true, 8, 48), (true, 12, 72), (true, 16, 64), (true, 24, 52), (false, 8, 14), (false, 16, 8), (false, 24, 12), (false, 32, 12), (false, 40, 10), (false, 48, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t059 59 joint q u) = true := by decide +kernel
end Check059

end Erdos197Density.Rows.CompleteBatch

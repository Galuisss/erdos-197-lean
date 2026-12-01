module
public import Erdos197Density.Rows.CompleteBatch.Data.Table063
import all Erdos197Density.Rows.CompleteBatch.Data.Table063
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table062
import all Erdos197Density.Rows.CompleteBatch.Data.Table062
import Erdos197Density.Rows.CompleteBatch.Data.Check055

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check063
-- Binary input SHA-256 92ab22b28095daef339437cbc12691d1bfe270a5b5b15766da946c43bdf6e413
nat_blobs "Check063.bin" [keep0 : 1078, m0_1 : 1078, m0_2 : 1078, m0_4 : 1078, m0_8 : 1078, m0_16 : 1078, m0_32 : 1078, m0_64 : 1078, m0_128 : 1078, m0_256 : 1078, m0_512 : 1078, m0_1024 : 1078, m0_2048 : 1078, m0_4096 : 1078, keep1 : 1078, m1_1 : 1078, m1_2 : 1078, m1_4 : 1078, m1_8 : 1078, m1_16 : 1078, m1_32 : 1078, m1_64 : 1078, m1_128 : 1078, m1_256 : 1078, m1_512 : 1078, m1_1024 : 1078, m1_2048 : 1078, m1_4096 : 1078]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 63, unpackEdges 54 0x1f3e1f00213e2104233e2308253e250c273e2710293e29142b3e2d3e2f3e313e333e353e373e393e3b3e3d3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 32, unpackEdges 29 0x1f1001101f1205121f1409141f161f181f1a1f1c1f1e1d1e1b1c191a17181516131411120f100d0e0b0c090a0708070605060304030201020100⟩, ⟨2, 4, 16, unpackEdges 15 0xf0801080f0a0f0c0f0e0d0e0b0c090a0708070605060304030201020100⟩, ⟨6, 8, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨14, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩, ⟨4096, m0_4096⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 63, unpackEdges 54 0x1f3e1f00213e2104233e2308253e250c273e2710293e29142b3e2d3e2f3e313e333e353e373e393e3b3e3d3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 32, unpackEdges 29 0x1f1001101f1205121f1409141f161f181f1a1f1c1f1e1d1e1b1c191a17181516131411120f100d0e0b0c090a0708070605060304030201020100⟩, ⟨2, 4, 16, unpackEdges 15 0xf0801080f0a0f0c0f0e0d0e0b0c090a0708070605060304030201020100⟩, ⟨6, 8, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨14, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩, ⟨4096, m1_4096⟩]⟩
public theorem link : Link 62 t062 t063 := ⟨4478, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 88), (true, 6, 164), (true, 16, 64), (true, 24, 52), (false, 8, 14), (false, 16, 8), (false, 24, 10), (false, 32, 12), (false, 40, 10), (false, 48, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t063 63 joint q u) = true := by decide +kernel
end Check063

end Erdos197Density.Rows.CompleteBatch

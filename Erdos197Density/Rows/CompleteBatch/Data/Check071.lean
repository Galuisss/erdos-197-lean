module
public import Erdos197Density.Rows.CompleteBatch.Data.Table071
import all Erdos197Density.Rows.CompleteBatch.Data.Table071
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table070
import all Erdos197Density.Rows.CompleteBatch.Data.Table070
import Erdos197Density.Rows.CompleteBatch.Data.Check063

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check071
-- Binary input SHA-256 ee0be8833b15c6297b6d89019017a88e7cb8b0065cd34250e4aa9c68b06ff5a2
nat_blobs "Check071.bin" [keep0 : 1412, m0_1 : 1412, m0_2 : 1412, m0_4 : 1412, m0_8 : 1412, m0_16 : 1412, m0_32 : 1412, m0_64 : 1412, m0_128 : 1412, m0_256 : 1412, m0_512 : 1412, m0_1024 : 1412, m0_2048 : 1412, m0_4096 : 1412, keep1 : 1412, m1_1 : 1412, m1_2 : 1412, m1_4 : 1412, m1_8 : 1412, m1_16 : 1412, m1_32 : 1412, m1_64 : 1412, m1_128 : 1412, m1_256 : 1412, m1_512 : 1412, m1_1024 : 1412, m1_2048 : 1412, m1_4096 : 1412]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 71, unpackEdges 60 0x2346230025462504274627082946290c2b462b102d462d142f46314633463546374639463b463d463f464146434645464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 36, unpackEdges 32 0x2312011223140514231609162318231a231c231e2320232221221f201d1e1b1c191a17181516131411120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨2, 4, 18, unpackEdges 17 0x110a030a110c110e11100f100d0e0b0c090a09080708050605040304030201020100⟩, ⟨6, 8, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨6, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩, ⟨4096, m0_4096⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 71, unpackEdges 60 0x2346230025462504274627082946290c2b462b102d462d142f46314633463546374639463b463d463f464146434645464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 36, unpackEdges 32 0x2312011223140514231609162318231a231c231e2320232221221f201d1e1b1c191a17181516131411120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨2, 4, 18, unpackEdges 17 0x110a030a110c110e11100f100d0e0b0c090a09080708050605040304030201020100⟩, ⟨6, 8, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨6, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩, ⟨4096, m1_4096⟩]⟩
public theorem link : Link 70 t070 t071 := ⟨5838, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 100), (true, 8, 52), (true, 24, 52), (false, 16, 8), (false, 32, 12), (false, 40, 10), (false, 48, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t071 71 joint q u) = true := by decide +kernel
end Check071

end Erdos197Density.Rows.CompleteBatch

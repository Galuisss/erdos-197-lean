module
public import Erdos197Density.Rows.CompleteBatch.Data.Table077
import all Erdos197Density.Rows.CompleteBatch.Data.Table077
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table076
import all Erdos197Density.Rows.CompleteBatch.Data.Table076
import Erdos197Density.Rows.CompleteBatch.Data.Check069

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check077
-- Binary input SHA-256 52d1048611d32eff9f4475fcfc1a47cffcfd5f6217e24cde14edcd6eedc616a1
nat_blobs "Check077.bin" [keep0 : 1812, m0_1 : 1812, m0_2 : 1812, m0_4 : 1812, m0_8 : 1812, m0_16 : 1812, m0_32 : 1812, m0_64 : 1812, m0_128 : 1812, m0_256 : 1812, m0_512 : 1812, m0_1024 : 1812, m0_2048 : 1812, m0_4096 : 1812, keep1 : 1812, m1_1 : 1812, m1_2 : 1812, m1_4 : 1812, m1_8 : 1812, m1_16 : 1812, m1_32 : 1812, m1_64 : 1812, m1_128 : 1812, m1_256 : 1812, m1_512 : 1812, m1_1024 : 1812, m1_2048 : 1812, m1_4096 : 1812]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 77, unpackEdges 64 0x274c2702294c29062b4c2b0a2d4c2d0e2f4c2f12314c3116334c354c374c394c3b4c3d4c3f4c414c434c454c474c494c4b4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 39, unpackEdges 34 0x1326130015261504172617081926190c1b261d261f262126232625262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 4, 20, unpackEdges 19 0x130a010a130c050c130e1310131211120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨4, 8, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨12, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩, ⟨4096, m0_4096⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 77, unpackEdges 64 0x274c2702294c29062b4c2b0a2d4c2d0e2f4c2f12314c3116334c354c374c394c3b4c3d4c3f4c414c434c454c474c494c4b4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 39, unpackEdges 34 0x1326130015261504172617081926190c1b261d261f262126232625262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 4, 20, unpackEdges 19 0x130a010a130c050c130e1310131211120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨4, 8, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨12, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩, ⟨4096, m1_4096⟩]⟩
public theorem link : Link 76 t076 t077 := ⟨7572, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 112), (false, 16, 8), (false, 32, 12)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t077 77 joint q u) = true := by decide +kernel
end Check077

end Erdos197Density.Rows.CompleteBatch

module
public import Erdos197Density.Rows.CompleteBatch.Data.Table039
import all Erdos197Density.Rows.CompleteBatch.Data.Table039
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table038
import all Erdos197Density.Rows.CompleteBatch.Data.Table038
import Erdos197Density.Rows.CompleteBatch.Data.Check031

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check039
-- Binary input SHA-256 5944cceaad82682f4f4b26a7a9681935a97bab7fbada65fa1eaaf88815d64674
nat_blobs "Check039.bin" [keep0 : 377, m0_1 : 377, m0_2 : 377, m0_4 : 377, m0_8 : 377, m0_16 : 377, m0_32 : 377, m0_64 : 377, m0_128 : 377, m0_256 : 377, m0_512 : 377, m0_1024 : 377, keep1 : 377, m1_1 : 377, m1_2 : 377, m1_4 : 377, m1_8 : 377, m1_16 : 377, m1_32 : 377, m1_64 : 377, m1_128 : 377, m1_256 : 377, m1_512 : 377, m1_1024 : 377]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 39, unpackEdges 34 0x1326130015261504172617081926190c1b261d261f262126232625262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 20, unpackEdges 19 0x130a010a130c050c130e1310131211120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨2, 4, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨6, 8, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 39, unpackEdges 34 0x1326130015261504172617081926190c1b261d261f262126232625262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 20, unpackEdges 19 0x130a010a130c050c130e1310131211120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨2, 4, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨6, 8, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩]⟩
public theorem link : Link 38 t038 t039 := ⟨1636, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 2, 112), (true, 4, 56), (true, 8, 64), (false, 8, 8), (false, 16, 12), (false, 32, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t039 39 joint q u) = true := by decide +kernel
end Check039

end Erdos197Density.Rows.CompleteBatch

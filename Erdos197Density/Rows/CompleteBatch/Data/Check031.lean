module
public import Erdos197Density.Rows.CompleteBatch.Data.Table031
import all Erdos197Density.Rows.CompleteBatch.Data.Table031
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table030
import all Erdos197Density.Rows.CompleteBatch.Data.Table030
import Erdos197Density.Rows.CompleteBatch.Data.Check023

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check031
-- Binary input SHA-256 3176698cc7cce834ee2809bf13217a4560c7dd6e4bffa732513262af83411e3c
nat_blobs "Check031.bin" [keep0 : 207, m0_1 : 207, m0_2 : 207, m0_4 : 207, m0_8 : 207, m0_16 : 207, m0_32 : 207, m0_64 : 207, m0_128 : 207, m0_256 : 207, m0_512 : 207, keep1 : 207, m1_1 : 207, m1_2 : 207, m1_4 : 207, m1_8 : 207, m1_16 : 207, m1_32 : 207, m1_64 : 207, m1_128 : 207, m1_256 : 207, m1_512 : 207]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 31, unpackEdges 29 0xf1e0f00111e1104131e1308151e171e191e1b1e1d1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨0, 2, 16, unpackEdges 15 0xf0801080f0a0f0c0f0e0d0e0b0c090a0708070605060304030201020100⟩, ⟨2, 4, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨6, 8, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 31, unpackEdges 29 0xf1e0f00111e1104131e1308151e171e191e1b1e1d1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨0, 2, 16, unpackEdges 15 0xf0801080f0a0f0c0f0e0d0e0b0c090a0708070605060304030201020100⟩, ⟨2, 4, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨6, 8, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩]⟩
public theorem link : Link 30 t030 t031 := ⟨886, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 2, 88), (true, 3, 160), (true, 4, 48), (true, 6, 68), (true, 8, 64), (true, 12, 52), (false, 4, 14), (false, 8, 8), (false, 12, 10), (false, 16, 12), (false, 20, 10), (false, 24, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t031 31 joint q u) = true := by decide +kernel
end Check031

end Erdos197Density.Rows.CompleteBatch

module
public import Erdos197Density.Rows.CompleteBatch.Data.Table041
import all Erdos197Density.Rows.CompleteBatch.Data.Table041
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table040
import all Erdos197Density.Rows.CompleteBatch.Data.Table040
import Erdos197Density.Rows.CompleteBatch.Data.Check033

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check041
-- Binary input SHA-256 cf31b90488141780c1b8d2d5ad3417def05f5c3590b25f80f96bbed9f83edde4
nat_blobs "Check041.bin" [keep0 : 447, m0_1 : 447, m0_2 : 447, m0_4 : 447, m0_8 : 447, m0_16 : 447, m0_32 : 447, m0_64 : 447, m0_128 : 447, m0_256 : 447, m0_512 : 447, m0_1024 : 447, keep1 : 447, m1_1 : 447, m1_2 : 447, m1_4 : 447, m1_8 : 447, m1_16 : 447, m1_32 : 447, m1_64 : 447, m1_128 : 447, m1_256 : 447, m1_512 : 447, m1_1024 : 447]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 41, unpackEdges 34 0x15281502172817061928190a1b281d281f28212823282528272827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 21, unpackEdges 20 0xb140b020d140d060f1411141314131211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨0, 4, 11, unpackEdges 12 0x50a0500070a090a09080706050605040304030201020100⟩, ⟨0, 8, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 41, unpackEdges 34 0x15281502172817061928190a1b281d281f28212823282528272827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 21, unpackEdges 20 0xb140b020d140d060f1411141314131211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨0, 4, 11, unpackEdges 12 0x50a0500070a090a09080706050605040304030201020100⟩, ⟨0, 8, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩]⟩
public theorem link : Link 40 t040 t041 := ⟨1888, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 2, 120), (true, 4, 60), (true, 8, 64), (false, 8, 10), (false, 16, 12), (false, 32, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t041 41 joint q u) = true := by decide +kernel
end Check041

end Erdos197Density.Rows.CompleteBatch

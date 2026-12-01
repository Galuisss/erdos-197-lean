module
public import Erdos197Density.Rows.CompleteBatch.Data.Table023
import all Erdos197Density.Rows.CompleteBatch.Data.Table023
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table022
import all Erdos197Density.Rows.CompleteBatch.Data.Table022
import Erdos197Density.Rows.CompleteBatch.Data.Check015

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check023
-- Binary input SHA-256 1b0822d7df27cca04eceebdff2359c6adcf02846ec2c309a9751f0524108b893
nat_blobs "Check023.bin" [keep0 : 116, m0_1 : 116, m0_2 : 116, m0_4 : 116, m0_8 : 116, m0_16 : 116, m0_32 : 116, m0_64 : 116, m0_128 : 116, m0_256 : 116, keep1 : 116, m1_1 : 116, m1_2 : 116, m1_4 : 116, m1_8 : 116, m1_16 : 116, m1_32 : 116, m1_64 : 116, m1_128 : 116, m1_256 : 116]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 23, unpackEdges 23 0xb160b000d160d040f161116131615161514131211100f0e0d0c0b0a090807080706050605040304030201020100⟩, ⟨0, 2, 12, unpackEdges 12 0xb0601060b080b0a090a0708050605040304030201020100⟩, ⟨2, 4, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 23, unpackEdges 23 0xb160b000d160d040f161116131615161514131211100f0e0d0c0b0a090807080706050605040304030201020100⟩, ⟨0, 2, 12, unpackEdges 12 0xb0601060b080b0a090a0708050605040304030201020100⟩, ⟨2, 4, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩]⟩
public theorem link : Link 22 t022 t023 := ⟨522, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 2, 64), (true, 4, 52), (true, 6, 64), (false, 4, 10), (false, 8, 10), (false, 12, 12), (false, 16, 10)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t023 23 joint q u) = true := by decide +kernel
end Check023

end Erdos197Density.Rows.CompleteBatch

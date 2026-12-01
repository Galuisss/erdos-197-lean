module
public import Erdos197Density.Rows.CompleteBatch.Data.Table029
import all Erdos197Density.Rows.CompleteBatch.Data.Table029
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table028
import all Erdos197Density.Rows.CompleteBatch.Data.Table028
import Erdos197Density.Rows.CompleteBatch.Data.Check021

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check029
-- Binary input SHA-256 36e91d890f25746d872f98b5e6809a786b40ec5d83414c814c847bc20d9a05d3
nat_blobs "Check029.bin" [keep0 : 187, m0_1 : 187, m0_2 : 187, m0_4 : 187, m0_8 : 187, m0_16 : 187, m0_32 : 187, m0_64 : 187, m0_128 : 187, m0_256 : 187, m0_512 : 187, keep1 : 187, m1_1 : 187, m1_2 : 187, m1_4 : 187, m1_8 : 187, m1_16 : 187, m1_32 : 187, m1_64 : 187, m1_128 : 187, m1_256 : 187, m1_512 : 187]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 29, unpackEdges 26 0xf1c0f02111c1106131c151c171c191c1b1c1b1a191817161514131211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨0, 2, 15, unpackEdges 17 0x70e0700090e09040b0e0d0e0d0c0b0a090807080706050605040304030201020100⟩, ⟨0, 4, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨4, 8, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 29, unpackEdges 26 0xf1c0f02111c1106131c151c171c191c1b1c1b1a191817161514131211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨0, 2, 15, unpackEdges 17 0x70e0700090e09040b0e0d0e0d0c0b0a090807080706050605040304030201020100⟩, ⟨0, 4, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨4, 8, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩]⟩
public theorem link : Link 28 t028 t029 := ⟨780, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 2, 84), (true, 4, 48), (true, 6, 68), (true, 8, 64), (true, 12, 52), (false, 4, 14), (false, 8, 8), (false, 12, 12), (false, 16, 12), (false, 20, 10), (false, 24, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t029 29 joint q u) = true := by decide +kernel
end Check029

end Erdos197Density.Rows.CompleteBatch

module
public import Erdos197Density.Rows.CompleteBatch.Data.Table028
import all Erdos197Density.Rows.CompleteBatch.Data.Table028
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table027
import all Erdos197Density.Rows.CompleteBatch.Data.Table027
import Erdos197Density.Rows.CompleteBatch.Data.Check020

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check028
-- Binary input SHA-256 6fb839305ac79dcaddd926888ed9b80eacb89266d7fb26bf63519cdd28f3fde5
nat_blobs "Check028.bin" [keep0 : 173, m0_1 : 173, m0_2 : 173, m0_4 : 173, m0_8 : 173, m0_16 : 173, m0_32 : 173, m0_64 : 173, m0_128 : 173, m0_256 : 173, m0_512 : 173, keep1 : 173, m1_1 : 173, m1_2 : 173, m1_4 : 173, m1_8 : 173, m1_16 : 173, m1_32 : 173, m1_64 : 173, m1_128 : 173, m1_256 : 173, m1_512 : 173]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 28, unpackEdges 25 0x1b0e010e1b1005101b121b141b161b181b1a191a17181516131411120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨1, 2, 14, unpackEdges 14 0xd0803080d0a0d0c0b0c090a07080706050605040304030201020100⟩, ⟨3, 4, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨3, 8, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 28, unpackEdges 25 0x1b0e010e1b1005101b121b141b161b181b1a191a17181516131411120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨1, 2, 14, unpackEdges 14 0xd0803080d0a0d0c0b0c090a07080706050605040304030201020100⟩, ⟨3, 4, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨3, 8, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩]⟩
public theorem link : Link 27 t027 t028 := ⟨747, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 2, 76), (true, 4, 48), (true, 6, 80), (true, 8, 64), (true, 12, 44), (false, 4, 12), (false, 8, 8), (false, 12, 12), (false, 16, 12), (false, 20, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t028 28 joint q u) = true := by decide +kernel
end Check028

end Erdos197Density.Rows.CompleteBatch

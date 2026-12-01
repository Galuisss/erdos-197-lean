module
public import Erdos197Density.Rows.CompleteBatch.Data.Table056
import all Erdos197Density.Rows.CompleteBatch.Data.Table056
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table055
import all Erdos197Density.Rows.CompleteBatch.Data.Table055
import Erdos197Density.Rows.CompleteBatch.Data.Check048

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check056
-- Binary input SHA-256 36439a30f2b9ddb41d753e909a954b92cde9c6e94e82fa49cdc5492000b8bfcf
nat_blobs "Check056.bin" [keep0 : 876, m0_1 : 876, m0_2 : 876, m0_4 : 876, m0_8 : 876, m0_16 : 876, m0_32 : 876, m0_64 : 876, m0_128 : 876, m0_256 : 876, m0_512 : 876, m0_1024 : 876, m0_2048 : 876, keep1 : 876, m1_1 : 876, m1_2 : 876, m1_4 : 876, m1_8 : 876, m1_16 : 876, m1_32 : 876, m1_64 : 876, m1_128 : 876, m1_256 : 876, m1_512 : 876, m1_1024 : 876, m1_2048 : 876]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 56, unpackEdges 48 0x371c011c371e051e3720092037220d223724112437263728372a372c372e37303732373437363536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 28, unpackEdges 25 0x1b0e010e1b1005101b121b141b161b181b1a191a17181516131411120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨3, 4, 14, unpackEdges 14 0xd0803080d0a0d0c0b0c090a07080706050605040304030201020100⟩, ⟨7, 8, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨7, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 56, unpackEdges 48 0x371c011c371e051e3720092037220d223724112437263728372a372c372e37303732373437363536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 28, unpackEdges 25 0x1b0e010e1b1005101b121b141b161b181b1a191a17181516131411120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨3, 4, 14, unpackEdges 14 0xd0803080d0a0d0c0b0c090a07080706050605040304030201020100⟩, ⟨7, 8, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨7, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩]⟩
public theorem link : Link 55 t055 t056 := ⟨3639, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 76), (true, 8, 48), (true, 12, 80), (true, 16, 64), (false, 8, 12), (false, 16, 8), (false, 24, 12), (false, 32, 12), (false, 40, 8), (false, 48, 6)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t056 56 joint q u) = true := by decide +kernel
end Check056

end Erdos197Density.Rows.CompleteBatch

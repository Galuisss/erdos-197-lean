module
public import Erdos197Density.Rows.CompleteBatch.Data.Table046
import all Erdos197Density.Rows.CompleteBatch.Data.Table046
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table045
import all Erdos197Density.Rows.CompleteBatch.Data.Table045
import Erdos197Density.Rows.CompleteBatch.Data.Check038

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check046
-- Binary input SHA-256 5a478e287d55d2f7e973237fc3ab1d0006717e244782b4a1f9a2ab7a8a1d2b82
nat_blobs "Check046.bin" [keep0 : 609, m0_1 : 609, m0_2 : 609, m0_4 : 609, m0_8 : 609, m0_16 : 609, m0_32 : 609, m0_64 : 609, m0_128 : 609, m0_256 : 609, m0_512 : 609, m0_1024 : 609, m0_2048 : 609, keep1 : 609, m1_1 : 609, m1_2 : 609, m1_4 : 609, m1_8 : 609, m1_16 : 609, m1_32 : 609, m1_64 : 609, m1_128 : 609, m1_256 : 609, m1_512 : 609, m1_1024 : 609, m1_2048 : 609]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 46, unpackEdges 38 0x2d1803182d1a071a2d1c0b1c2d1e2d202d222d242d262d282d2a2d2c2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 23, unpackEdges 23 0xb160b000d160d040f161116131615161514131211100f0e0d0c0b0a090807080706050605040304030201020100⟩, ⟨1, 4, 12, unpackEdges 12 0xb0601060b080b0a090a0708050605040304030201020100⟩, ⟨5, 8, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 46, unpackEdges 38 0x2d1803182d1a071a2d1c0b1c2d1e2d202d222d242d262d282d2a2d2c2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 23, unpackEdges 23 0xb160b000d160d040f161116131615161514131211100f0e0d0c0b0a090807080706050605040304030201020100⟩, ⟨1, 4, 12, unpackEdges 12 0xb0601060b080b0a090a0708050605040304030201020100⟩, ⟨5, 8, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩]⟩
public theorem link : Link 45 t045 t046 := ⟨2598, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 64), (true, 8, 52), (true, 12, 68), (true, 16, 60), (false, 8, 10), (false, 16, 10), (false, 32, 10), (false, 40, 6)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t046 46 joint q u) = true := by decide +kernel
end Check046

end Erdos197Density.Rows.CompleteBatch

module
public import Erdos197Density.Rows.CompleteBatch.Data.Table057
import all Erdos197Density.Rows.CompleteBatch.Data.Table057
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table056
import all Erdos197Density.Rows.CompleteBatch.Data.Table056
import Erdos197Density.Rows.CompleteBatch.Data.Check049

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check057
-- Binary input SHA-256 21e56d0788111ac37c712746067a94709942c0154a6e30bd31fc1049f75257f7
nat_blobs "Check057.bin" [keep0 : 910, m0_1 : 910, m0_2 : 910, m0_4 : 910, m0_8 : 910, m0_16 : 910, m0_32 : 910, m0_64 : 910, m0_128 : 910, m0_256 : 910, m0_512 : 910, m0_1024 : 910, m0_2048 : 910, keep1 : 910, m1_1 : 910, m1_2 : 910, m1_4 : 910, m1_8 : 910, m1_16 : 910, m1_32 : 910, m1_64 : 910, m1_128 : 910, m1_256 : 910, m1_512 : 910, m1_1024 : 910, m1_2048 : 910]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 57, unpackEdges 48 0x1d381d021f381f062138210a2338230e25382512273829382b382d382f38313833383538373837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 29, unpackEdges 26 0xf1c0f02111c1106131c151c171c191c1b1c1b1a191817161514131211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨0, 4, 15, unpackEdges 17 0x70e0700090e09040b0e0d0e0d0c0b0a090807080706050605040304030201020100⟩, ⟨0, 8, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨8, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 57, unpackEdges 48 0x1d381d021f381f062138210a2338230e25382512273829382b382d382f38313833383538373837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 29, unpackEdges 26 0xf1c0f02111c1106131c151c171c191c1b1c1b1a191817161514131211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨0, 4, 15, unpackEdges 17 0x70e0700090e09040b0e0d0e0d0c0b0a090807080706050605040304030201020100⟩, ⟨0, 8, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨8, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩]⟩
public theorem link : Link 56 t056 t057 := ⟨3710, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 84), (true, 8, 48), (true, 12, 80), (true, 16, 64), (false, 8, 14), (false, 16, 8), (false, 24, 12), (false, 32, 12), (false, 40, 10), (false, 48, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t057 57 joint q u) = true := by decide +kernel
end Check057

end Erdos197Density.Rows.CompleteBatch

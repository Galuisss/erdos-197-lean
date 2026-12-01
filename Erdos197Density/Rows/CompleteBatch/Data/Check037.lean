module
public import Erdos197Density.Rows.CompleteBatch.Data.Table037
import all Erdos197Density.Rows.CompleteBatch.Data.Table037
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table036
import all Erdos197Density.Rows.CompleteBatch.Data.Table036
import Erdos197Density.Rows.CompleteBatch.Data.Check029

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check037
-- Binary input SHA-256 529bd6f8ceed725a4899986b63fce876024743a130fb9baf255d4b31a0d36903
nat_blobs "Check037.bin" [keep0 : 315, m0_1 : 315, m0_2 : 315, m0_4 : 315, m0_8 : 315, m0_16 : 315, m0_32 : 315, m0_64 : 315, m0_128 : 315, m0_256 : 315, m0_512 : 315, m0_1024 : 315, keep1 : 315, m1_1 : 315, m1_2 : 315, m1_4 : 315, m1_8 : 315, m1_16 : 315, m1_32 : 315, m1_64 : 315, m1_128 : 315, m1_256 : 315, m1_512 : 315, m1_1024 : 315]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 37, unpackEdges 31 0x13241302152415061724170a19241b241d241f2421242324232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 19, unpackEdges 19 0x91209000b120b040d120f12111211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨0, 4, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨4, 8, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 37, unpackEdges 31 0x13241302152415061724170a19241b241d241f2421242324232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 19, unpackEdges 19 0x91209000b120b040d120f12111211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨0, 4, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨4, 8, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩]⟩
public theorem link : Link 36 t036 t037 := ⟨1376, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 2, 108), (true, 4, 52), (true, 8, 52), (true, 12, 56), (true, 16, 44), (false, 8, 8), (false, 16, 10), (false, 20, 10), (false, 32, 6)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t037 37 joint q u) = true := by decide +kernel
end Check037

end Erdos197Density.Rows.CompleteBatch

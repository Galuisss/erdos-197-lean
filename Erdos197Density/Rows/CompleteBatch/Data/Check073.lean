module
public import Erdos197Density.Rows.CompleteBatch.Data.Table073
import all Erdos197Density.Rows.CompleteBatch.Data.Table073
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table072
import all Erdos197Density.Rows.CompleteBatch.Data.Table072
import Erdos197Density.Rows.CompleteBatch.Data.Check065

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check073
-- Binary input SHA-256 1e317bd9cde2ed0bd25f163cfb09c9fc1a5a03abdd4370eab2a64fd4b5ba26ce
nat_blobs "Check073.bin" [keep0 : 1510, m0_1 : 1510, m0_2 : 1510, m0_4 : 1510, m0_8 : 1510, m0_16 : 1510, m0_32 : 1510, m0_64 : 1510, m0_128 : 1510, m0_256 : 1510, m0_512 : 1510, m0_1024 : 1510, m0_2048 : 1510, m0_4096 : 1510, keep1 : 1510, m1_1 : 1510, m1_2 : 1510, m1_4 : 1510, m1_8 : 1510, m1_16 : 1510, m1_32 : 1510, m1_64 : 1510, m1_128 : 1510, m1_256 : 1510, m1_512 : 1510, m1_1024 : 1510, m1_2048 : 1510, m1_4096 : 1510]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 73, unpackEdges 61 0x25482502274827062948290a2b482b0e2d482d122f482f16314833483548374839483b483d483f48414843484548474847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 37, unpackEdges 31 0x13241302152415061724170a19241b241d241f2421242324232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 4, 19, unpackEdges 19 0x91209000b120b040d120f12111211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨0, 8, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨8, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩, ⟨4096, m0_4096⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 73, unpackEdges 61 0x25482502274827062948290a2b482b0e2d482d122f482f16314833483548374839483b483d483f48414843484548474847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 37, unpackEdges 31 0x13241302152415061724170a19241b241d241f2421242324232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 4, 19, unpackEdges 19 0x91209000b120b040d120f12111211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨0, 8, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨8, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩, ⟨4096, m1_4096⟩]⟩
public theorem link : Link 72 t072 t073 := ⟨6326, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 108), (true, 8, 52), (true, 24, 56), (false, 16, 8), (false, 32, 10), (false, 40, 10)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t073 73 joint q u) = true := by decide +kernel
end Check073

end Erdos197Density.Rows.CompleteBatch

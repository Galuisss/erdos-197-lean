module
public import Erdos197Density.Rows.CompleteBatch.Data.Table051
import all Erdos197Density.Rows.CompleteBatch.Data.Table051
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table050
import all Erdos197Density.Rows.CompleteBatch.Data.Table050
import Erdos197Density.Rows.CompleteBatch.Data.Check043

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check051
-- Binary input SHA-256 bbf87281d850b8dc0a63186969d159b68ba7400d3dfe3a722cdb84a5aa45fee0
nat_blobs "Check051.bin" [keep0 : 766, m0_1 : 766, m0_2 : 766, m0_4 : 766, m0_8 : 766, m0_16 : 766, m0_32 : 766, m0_64 : 766, m0_128 : 766, m0_256 : 766, m0_512 : 766, m0_1024 : 766, m0_2048 : 766, keep1 : 766, m1_1 : 766, m1_2 : 766, m1_4 : 766, m1_8 : 766, m1_16 : 766, m1_32 : 766, m1_64 : 766, m1_128 : 766, m1_256 : 766, m1_512 : 766, m1_1024 : 766, m1_2048 : 766]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 51, unpackEdges 44 0x193219001b321b041d321d081f321f0c2132211023322532273229322b322d322f32313231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 26, unpackEdges 24 0x190e030e19100710191219141916191817181516131411120f100d0e0b0c090a09080708050605040304030201020100⟩, ⟨2, 4, 13, unpackEdges 13 0x70c0702090c0b0c0b0a09080706050605040304030201020100⟩, ⟨2, 8, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨2, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 51, unpackEdges 44 0x193219001b321b041d321d081f321f0c2132211023322532273229322b322d322f32313231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 26, unpackEdges 24 0x190e030e19100710191219141916191817181516131411120f100d0e0b0c090a09080708050605040304030201020100⟩, ⟨2, 4, 13, unpackEdges 13 0x70c0702090c0b0c0b0a09080706050605040304030201020100⟩, ⟨2, 8, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨2, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩]⟩
public theorem link : Link 50 t050 t051 := ⟨3124, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 72), (true, 8, 52), (true, 12, 80), (true, 24, 40), (false, 8, 12), (false, 16, 10), (false, 24, 12), (false, 32, 12), (false, 48, 4)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t051 51 joint q u) = true := by decide +kernel
end Check051

end Erdos197Density.Rows.CompleteBatch

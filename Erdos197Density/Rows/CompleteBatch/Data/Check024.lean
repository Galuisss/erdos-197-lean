module
public import Erdos197Density.Rows.CompleteBatch.Data.Table024
import all Erdos197Density.Rows.CompleteBatch.Data.Table024
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table023
import all Erdos197Density.Rows.CompleteBatch.Data.Table023
import Erdos197Density.Rows.CompleteBatch.Data.Check016

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check024
-- Binary input SHA-256 13e141a94b481109a52e8752fe18f5c1aa3e7038ac4492e43be61c12c20216e2
nat_blobs "Check024.bin" [keep0 : 131, m0_1 : 131, m0_2 : 131, m0_4 : 131, m0_8 : 131, m0_16 : 131, m0_32 : 131, m0_64 : 131, m0_128 : 131, m0_256 : 131, keep1 : 131, m1_1 : 131, m1_2 : 131, m1_4 : 131, m1_8 : 131, m1_16 : 131, m1_32 : 131, m1_64 : 131, m1_128 : 131, m1_256 : 131]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 24, unpackEdges 22 0x170c010c170e050e17101712171417161516131411120f100d0e0b0c090a0708070605060304030201020100⟩, ⟨1, 2, 12, unpackEdges 12 0xb0601060b080b0a090a0708050605040304030201020100⟩, ⟨3, 4, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 24, unpackEdges 22 0x170c010c170e050e17101712171417161516131411120f100d0e0b0c090a0708070605060304030201020100⟩, ⟨1, 2, 12, unpackEdges 12 0xb0601060b080b0a090a0708050605040304030201020100⟩, ⟨3, 4, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩]⟩
public theorem link : Link 23 t023 t024 := ⟨598, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 2, 64), (true, 4, 52), (true, 6, 68), (false, 4, 10), (false, 8, 10), (false, 12, 12), (false, 16, 10), (false, 20, 6)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t024 24 joint q u) = true := by decide +kernel
end Check024

end Erdos197Density.Rows.CompleteBatch

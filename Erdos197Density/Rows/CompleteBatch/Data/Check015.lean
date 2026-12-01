module
public import Erdos197Density.Rows.CompleteBatch.Data.Table015
import all Erdos197Density.Rows.CompleteBatch.Data.Table015
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table014
import all Erdos197Density.Rows.CompleteBatch.Data.Table014
import Erdos197Density.Rows.CompleteBatch.Data.Check007

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check015
-- Binary input SHA-256 a4126ab67d48bbd78ba37dd3f6526b599b1ac86b17cf1c7d620930215ac1869e
nat_blobs "Check015.bin" [keep0 : 37, m0_1 : 37, m0_2 : 37, m0_4 : 37, m0_8 : 37, m0_16 : 37, m0_32 : 37, m0_64 : 37, m0_128 : 37, keep1 : 37, m1_1 : 37, m1_2 : 37, m1_4 : 37, m1_8 : 37, m1_16 : 37, m1_32 : 37, m1_64 : 37, m1_128 : 37]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 15, unpackEdges 17 0x70e0700090e09040b0e0d0e0d0c0b0a090807080706050605040304030201020100⟩, ⟨0, 2, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨2, 4, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 15, unpackEdges 17 0x70e0700090e09040b0e0d0e0d0c0b0a090807080706050605040304030201020100⟩, ⟨0, 2, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨2, 4, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩]⟩
public theorem link : Link 14 t014 t015 := ⟨160, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 1, 84), (true, 2, 44), (true, 3, 64), (true, 4, 52), (true, 6, 40), (false, 2, 14), (false, 4, 8), (false, 6, 10), (false, 8, 10)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t015 15 joint q u) = true := by decide +kernel
end Check015

end Erdos197Density.Rows.CompleteBatch

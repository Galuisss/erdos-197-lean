module
public import Erdos197Density.Rows.CompleteBatch.Data.Table013
import all Erdos197Density.Rows.CompleteBatch.Data.Table013
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table012
import all Erdos197Density.Rows.CompleteBatch.Data.Table012
import Erdos197Density.Rows.CompleteBatch.Data.Check005

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check013
-- Binary input SHA-256 39b784229408f4b014a4d8ec6a9e90590fe3f366fe228a3a06dbb51c0c80eb96
nat_blobs "Check013.bin" [keep0 : 29, m0_1 : 29, m0_2 : 29, m0_4 : 29, m0_8 : 29, m0_16 : 29, m0_32 : 29, m0_64 : 29, keep1 : 29, m1_1 : 29, m1_2 : 29, m1_4 : 29, m1_8 : 29, m1_16 : 29, m1_32 : 29, m1_64 : 29]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 13, unpackEdges 13 0x70c0702090c0b0c0b0a09080706050605040304030201020100⟩, ⟨0, 2, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨0, 4, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 13, unpackEdges 13 0x70c0702090c0b0c0b0a09080706050605040304030201020100⟩, ⟨0, 2, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨0, 4, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩]⟩
public theorem link : Link 12 t012 t013 := ⟨126, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 1, 72), (true, 2, 44), (true, 3, 56), (true, 4, 56), (true, 6, 28), (false, 2, 12), (false, 4, 8), (false, 6, 10)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t013 13 joint q u) = true := by decide +kernel
end Check013

end Erdos197Density.Rows.CompleteBatch

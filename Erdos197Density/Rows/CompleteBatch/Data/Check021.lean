module
public import Erdos197Density.Rows.CompleteBatch.Data.Table021
import all Erdos197Density.Rows.CompleteBatch.Data.Table021
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table020
import all Erdos197Density.Rows.CompleteBatch.Data.Table020
import Erdos197Density.Rows.CompleteBatch.Data.Check013

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check021
-- Binary input SHA-256 b04dfd3e59e3f1e57f106f8333cf3e80eceb17bdcf496a56da7ba2b7b41a743a
nat_blobs "Check021.bin" [keep0 : 89, m0_1 : 89, m0_2 : 89, m0_4 : 89, m0_8 : 89, m0_16 : 89, m0_32 : 89, m0_64 : 89, m0_128 : 89, m0_256 : 89, keep1 : 89, m1_1 : 89, m1_2 : 89, m1_4 : 89, m1_8 : 89, m1_16 : 89, m1_32 : 89, m1_64 : 89, m1_128 : 89, m1_256 : 89]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 21, unpackEdges 20 0xb140b020d140d060f1411141314131211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨0, 2, 11, unpackEdges 12 0x50a0500070a090a09080706050605040304030201020100⟩, ⟨0, 4, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 21, unpackEdges 20 0xb140b020d140d060f1411141314131211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨0, 2, 11, unpackEdges 12 0x50a0500070a090a09080706050605040304030201020100⟩, ⟨0, 4, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩]⟩
public theorem link : Link 20 t020 t021 := ⟨398, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 1, 120), (true, 2, 60), (true, 4, 52), (true, 6, 56), (true, 8, 52), (false, 4, 10), (false, 8, 10), (false, 16, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t021 21 joint q u) = true := by decide +kernel
end Check021

end Erdos197Density.Rows.CompleteBatch

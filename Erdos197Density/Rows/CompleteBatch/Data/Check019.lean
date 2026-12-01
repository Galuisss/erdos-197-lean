module
public import Erdos197Density.Rows.CompleteBatch.Data.Table019
import all Erdos197Density.Rows.CompleteBatch.Data.Table019
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table018
import all Erdos197Density.Rows.CompleteBatch.Data.Table018
import Erdos197Density.Rows.CompleteBatch.Data.Check011

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check019
-- Binary input SHA-256 e54966c0de3559ce21621ee6f8e31b181d4c3a59ed177e71fb4975607430d77e
nat_blobs "Check019.bin" [keep0 : 63, m0_1 : 63, m0_2 : 63, m0_4 : 63, m0_8 : 63, m0_16 : 63, m0_32 : 63, m0_64 : 63, m0_128 : 63, keep1 : 63, m1_1 : 63, m1_2 : 63, m1_4 : 63, m1_8 : 63, m1_16 : 63, m1_32 : 63, m1_64 : 63, m1_128 : 63]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 19, unpackEdges 19 0x91209000b120b040d120f12111211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨0, 2, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨2, 4, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 19, unpackEdges 19 0x91209000b120b040d120f12111211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨0, 2, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨2, 4, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩]⟩
public theorem link : Link 18 t018 t019 := ⟨298, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 1, 108), (true, 2, 52), (true, 4, 52), (true, 6, 56), (true, 8, 44), (false, 4, 8), (false, 8, 10), (false, 10, 10)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t019 19 joint q u) = true := by decide +kernel
end Check019

end Erdos197Density.Rows.CompleteBatch

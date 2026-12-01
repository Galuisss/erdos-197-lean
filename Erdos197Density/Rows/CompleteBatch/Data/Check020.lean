module
public import Erdos197Density.Rows.CompleteBatch.Data.Table020
import all Erdos197Density.Rows.CompleteBatch.Data.Table020
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table019
import all Erdos197Density.Rows.CompleteBatch.Data.Table019
import Erdos197Density.Rows.CompleteBatch.Data.Check012

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check020
-- Binary input SHA-256 7c96bd92f8eca78d01db3cee13f608ba291b28cfee0e98444941fde13b010405
nat_blobs "Check020.bin" [keep0 : 75, m0_1 : 75, m0_2 : 75, m0_4 : 75, m0_8 : 75, m0_16 : 75, m0_32 : 75, m0_64 : 75, m0_128 : 75, keep1 : 75, m1_1 : 75, m1_2 : 75, m1_4 : 75, m1_8 : 75, m1_16 : 75, m1_32 : 75, m1_64 : 75, m1_128 : 75]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 20, unpackEdges 19 0x130a010a130c050c130e1310131211120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨1, 2, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨3, 4, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 20, unpackEdges 19 0x130a010a130c050c130e1310131211120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨1, 2, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨3, 4, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩]⟩
public theorem link : Link 19 t019 t020 := ⟨355, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 1, 112), (true, 2, 56), (true, 4, 64), (true, 8, 56), (false, 4, 8), (false, 8, 12)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t020 20 joint q u) = true := by decide +kernel
end Check020

end Erdos197Density.Rows.CompleteBatch

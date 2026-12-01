module
public import Erdos197Density.Rows.CompleteBatch.Data.Table018
import all Erdos197Density.Rows.CompleteBatch.Data.Table018
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table017
import all Erdos197Density.Rows.CompleteBatch.Data.Table017
import Erdos197Density.Rows.CompleteBatch.Data.Check010

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check018
-- Binary input SHA-256 0c444c10ba7fb27ab654248c5920f87425efe492dd96837db3a4c2039dd0760d
nat_blobs "Check018.bin" [keep0 : 54, m0_1 : 54, m0_2 : 54, m0_4 : 54, m0_8 : 54, m0_16 : 54, m0_32 : 54, m0_64 : 54, m0_128 : 54, keep1 : 54, m1_1 : 54, m1_2 : 54, m1_4 : 54, m1_8 : 54, m1_16 : 54, m1_32 : 54, m1_64 : 54, m1_128 : 54]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 18, unpackEdges 17 0x110a030a110c110e11100f100d0e0b0c090a09080708050605040304030201020100⟩, ⟨1, 2, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨1, 4, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 18, unpackEdges 17 0x110a030a110c110e11100f100d0e0b0c090a09080708050605040304030201020100⟩, ⟨1, 2, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨1, 4, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩]⟩
public theorem link : Link 17 t017 t018 := ⟨252, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 1, 100), (true, 2, 52), (true, 4, 52), (true, 6, 48), (true, 8, 36), (false, 4, 8), (false, 8, 10), (false, 10, 10), (false, 12, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t018 18 joint q u) = true := by decide +kernel
end Check018

end Erdos197Density.Rows.CompleteBatch

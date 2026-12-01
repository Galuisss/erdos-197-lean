module
public import Erdos197Density.Rows.CompleteBatch.Data.Table022
import all Erdos197Density.Rows.CompleteBatch.Data.Table022
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table021
import all Erdos197Density.Rows.CompleteBatch.Data.Table021
import Erdos197Density.Rows.CompleteBatch.Data.Check014

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check022
-- Binary input SHA-256 0ea7d6896abb9eba49c1227b253f66f96f957b4ff0af9d8a868ac47363145f8f
nat_blobs "Check022.bin" [keep0 : 100, m0_1 : 100, m0_2 : 100, m0_4 : 100, m0_8 : 100, m0_16 : 100, m0_32 : 100, m0_64 : 100, m0_128 : 100, m0_256 : 100, keep1 : 100, m1_1 : 100, m1_2 : 100, m1_4 : 100, m1_8 : 100, m1_16 : 100, m1_32 : 100, m1_64 : 100, m1_128 : 100, m1_256 : 100]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 22, unpackEdges 20 0x150c030c150e151015121514131411120f100d0e0b0c090a07080706050605040304030201020100⟩, ⟨1, 2, 11, unpackEdges 12 0x50a0500070a090a09080706050605040304030201020100⟩, ⟨1, 4, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 22, unpackEdges 20 0x150c030c150e151015121514131411120f100d0e0b0c090a07080706050605040304030201020100⟩, ⟨1, 2, 11, unpackEdges 12 0x50a0500070a090a09080706050605040304030201020100⟩, ⟨1, 4, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩]⟩
public theorem link : Link 21 t021 t022 := ⟨462, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 2, 60), (true, 4, 52), (true, 6, 68), (false, 4, 10), (false, 8, 10), (false, 16, 10)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t022 22 joint q u) = true := by decide +kernel
end Check022

end Erdos197Density.Rows.CompleteBatch

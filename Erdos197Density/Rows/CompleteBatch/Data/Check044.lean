module
public import Erdos197Density.Rows.CompleteBatch.Data.Table044
import all Erdos197Density.Rows.CompleteBatch.Data.Table044
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table043
import all Erdos197Density.Rows.CompleteBatch.Data.Table043
import Erdos197Density.Rows.CompleteBatch.Data.Check036

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check044
-- Binary input SHA-256 0e2a06d580e0123cb827429013c4fe4e45642609bca27445f2d21692c2a44dd5
nat_blobs "Check044.bin" [keep0 : 535, m0_1 : 535, m0_2 : 535, m0_4 : 535, m0_8 : 535, m0_16 : 535, m0_32 : 535, m0_64 : 535, m0_128 : 535, m0_256 : 535, m0_512 : 535, m0_1024 : 535, keep1 : 535, m1_1 : 535, m1_2 : 535, m1_4 : 535, m1_8 : 535, m1_16 : 535, m1_32 : 535, m1_64 : 535, m1_128 : 535, m1_256 : 535, m1_512 : 535, m1_1024 : 535]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 44, unpackEdges 38 0x2b1601162b1805182b1a091a2b1c0d1c2b1e2b202b222b242b262b282b2a292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 22, unpackEdges 20 0x150c030c150e151015121514131411120f100d0e0b0c090a07080706050605040304030201020100⟩, ⟨3, 4, 11, unpackEdges 12 0x50a0500070a090a09080706050605040304030201020100⟩, ⟨3, 8, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 44, unpackEdges 38 0x2b1601162b1805182b1a091a2b1c0d1c2b1e2b202b222b242b262b282b2a292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 22, unpackEdges 20 0x150c030c150e151015121514131411120f100d0e0b0c090a07080706050605040304030201020100⟩, ⟨3, 4, 11, unpackEdges 12 0x50a0500070a090a09080706050605040304030201020100⟩, ⟨3, 8, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩]⟩
public theorem link : Link 43 t043 t044 := ⟨2290, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 60), (true, 8, 52), (true, 12, 68), (true, 16, 60), (false, 8, 10), (false, 16, 10), (false, 32, 10), (false, 40, 4)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t044 44 joint q u) = true := by decide +kernel
end Check044

end Erdos197Density.Rows.CompleteBatch

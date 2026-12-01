module
public import Erdos197Density.Rows.CompleteBatch.Data.Table042
import all Erdos197Density.Rows.CompleteBatch.Data.Table042
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table041
import all Erdos197Density.Rows.CompleteBatch.Data.Table041
import Erdos197Density.Rows.CompleteBatch.Data.Check034

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check042
-- Binary input SHA-256 ec215fde2272ac86a78244e19679b70a1087165787b853f33ee58a695c7073d0
nat_blobs "Check042.bin" [keep0 : 472, m0_1 : 472, m0_2 : 472, m0_4 : 472, m0_8 : 472, m0_16 : 472, m0_32 : 472, m0_64 : 472, m0_128 : 472, m0_256 : 472, m0_512 : 472, m0_1024 : 472, keep1 : 472, m1_1 : 472, m1_2 : 472, m1_4 : 472, m1_8 : 472, m1_16 : 472, m1_32 : 472, m1_64 : 472, m1_128 : 472, m1_256 : 472, m1_512 : 472, m1_1024 : 472]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 42, unpackEdges 35 0x2916031629180718291a0b1a291c291e2920292229242926292827282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 21, unpackEdges 20 0xb140b020d140d060f1411141314131211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨1, 4, 11, unpackEdges 12 0x50a0500070a090a09080706050605040304030201020100⟩, ⟨1, 8, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 42, unpackEdges 35 0x2916031629180718291a0b1a291c291e2920292229242926292827282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 21, unpackEdges 20 0xb140b020d140d060f1411141314131211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨1, 4, 11, unpackEdges 12 0x50a0500070a090a09080706050605040304030201020100⟩, ⟨1, 8, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩]⟩
public theorem link : Link 41 t041 t042 := ⟨2002, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 60), (true, 12, 68), (true, 16, 60), (false, 8, 10), (false, 16, 10), (false, 32, 10)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t042 42 joint q u) = true := by decide +kernel
end Check042

end Erdos197Density.Rows.CompleteBatch

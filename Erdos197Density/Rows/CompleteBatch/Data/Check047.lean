module
public import Erdos197Density.Rows.CompleteBatch.Data.Table047
import all Erdos197Density.Rows.CompleteBatch.Data.Table047
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table046
import all Erdos197Density.Rows.CompleteBatch.Data.Table046
import Erdos197Density.Rows.CompleteBatch.Data.Check039

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check047
-- Binary input SHA-256 d45a6c2336375605e9b687c051c6ce8f282cfb253fa5ddd45f81639b2cf0e78c
nat_blobs "Check047.bin" [keep0 : 650, m0_1 : 650, m0_2 : 650, m0_4 : 650, m0_8 : 650, m0_16 : 650, m0_32 : 650, m0_64 : 650, m0_128 : 650, m0_256 : 650, m0_512 : 650, m0_1024 : 650, m0_2048 : 650, keep1 : 650, m1_1 : 650, m1_2 : 650, m1_4 : 650, m1_8 : 650, m1_16 : 650, m1_32 : 650, m1_64 : 650, m1_128 : 650, m1_256 : 650, m1_512 : 650, m1_1024 : 650, m1_2048 : 650]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 47, unpackEdges 40 0x172e1700192e19041b2e1b081d2e1d0c1f2e212e232e252e272e292e2b2e2d2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 24, unpackEdges 22 0x170c010c170e050e17101712171417161516131411120f100d0e0b0c090a0708070605060304030201020100⟩, ⟨2, 4, 12, unpackEdges 12 0xb0601060b080b0a090a0708050605040304030201020100⟩, ⟨6, 8, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 47, unpackEdges 40 0x172e1700192e19041b2e1b081d2e1d0c1f2e212e232e252e272e292e2b2e2d2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 24, unpackEdges 22 0x170c010c170e050e17101712171417161516131411120f100d0e0b0c090a0708070605060304030201020100⟩, ⟨2, 4, 12, unpackEdges 12 0xb0601060b080b0a090a0708050605040304030201020100⟩, ⟨6, 8, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩]⟩
public theorem link : Link 46 t046 t047 := ⟨2774, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 64), (true, 8, 52), (true, 12, 68), (true, 16, 60), (false, 8, 10), (false, 16, 10), (false, 24, 12), (false, 32, 10), (false, 40, 6)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t047 47 joint q u) = true := by decide +kernel
end Check047

end Erdos197Density.Rows.CompleteBatch

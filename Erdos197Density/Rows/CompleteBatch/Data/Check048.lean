module
public import Erdos197Density.Rows.CompleteBatch.Data.Table048
import all Erdos197Density.Rows.CompleteBatch.Data.Table048
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table047
import all Erdos197Density.Rows.CompleteBatch.Data.Table047
import Erdos197Density.Rows.CompleteBatch.Data.Check040

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check048
-- Binary input SHA-256 f726d776f2ecbdf0d0e13158aa5000ac9ba48a77a933a6d5d161f3984e56390d
nat_blobs "Check048.bin" [keep0 : 694, m0_1 : 694, m0_2 : 694, m0_4 : 694, m0_8 : 694, m0_16 : 694, m0_32 : 694, m0_64 : 694, m0_128 : 694, m0_256 : 694, m0_512 : 694, m0_1024 : 694, m0_2048 : 694, keep1 : 694, m1_1 : 694, m1_2 : 694, m1_4 : 694, m1_8 : 694, m1_16 : 694, m1_32 : 694, m1_64 : 694, m1_128 : 694, m1_256 : 694, m1_512 : 694, m1_1024 : 694, m1_2048 : 694]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 48, unpackEdges 41 0x2f1801182f1a051a2f1c091c2f1e0d1e2f202f222f242f262f282f2a2f2c2f2e2d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 24, unpackEdges 22 0x170c010c170e050e17101712171417161516131411120f100d0e0b0c090a0708070605060304030201020100⟩, ⟨3, 4, 12, unpackEdges 12 0xb0601060b080b0a090a0708050605040304030201020100⟩, ⟨7, 8, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 48, unpackEdges 41 0x2f1801182f1a051a2f1c091c2f1e0d1e2f202f222f242f262f282f2a2f2c2f2e2d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 24, unpackEdges 22 0x170c010c170e050e17101712171417161516131411120f100d0e0b0c090a0708070605060304030201020100⟩, ⟨3, 4, 12, unpackEdges 12 0xb0601060b080b0a090a0708050605040304030201020100⟩, ⟨7, 8, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩]⟩
public theorem link : Link 47 t047 t048 := ⟨2966, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 64), (true, 8, 52), (true, 12, 68), (true, 16, 60), (false, 8, 10), (false, 16, 10), (false, 24, 12), (false, 32, 10), (false, 40, 6)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t048 48 joint q u) = true := by decide +kernel
end Check048

end Erdos197Density.Rows.CompleteBatch

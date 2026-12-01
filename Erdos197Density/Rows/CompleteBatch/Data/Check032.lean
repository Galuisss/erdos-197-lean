module
public import Erdos197Density.Rows.CompleteBatch.Data.Table032
import all Erdos197Density.Rows.CompleteBatch.Data.Table032
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table031
import all Erdos197Density.Rows.CompleteBatch.Data.Table031
import Erdos197Density.Rows.CompleteBatch.Data.Check024

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check032
-- Binary input SHA-256 14ba720e5d126a9653035661eebe7cb2a827b71996f4a94920115976dee160f0
nat_blobs "Check032.bin" [keep0 : 222, m0_1 : 222, m0_2 : 222, m0_4 : 222, m0_8 : 222, m0_16 : 222, m0_32 : 222, m0_64 : 222, m0_128 : 222, m0_256 : 222, m0_512 : 222, keep1 : 222, m1_1 : 222, m1_2 : 222, m1_4 : 222, m1_8 : 222, m1_16 : 222, m1_32 : 222, m1_64 : 222, m1_128 : 222, m1_256 : 222, m1_512 : 222]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 32, unpackEdges 29 0x1f1001101f1205121f1409141f161f181f1a1f1c1f1e1d1e1b1c191a17181516131411120f100d0e0b0c090a0708070605060304030201020100⟩, ⟨1, 2, 16, unpackEdges 15 0xf0801080f0a0f0c0f0e0d0e0b0c090a0708070605060304030201020100⟩, ⟨3, 4, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨7, 8, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 32, unpackEdges 29 0x1f1001101f1205121f1409141f161f181f1a1f1c1f1e1d1e1b1c191a17181516131411120f100d0e0b0c090a0708070605060304030201020100⟩, ⟨1, 2, 16, unpackEdges 15 0xf0801080f0a0f0c0f0e0d0e0b0c090a0708070605060304030201020100⟩, ⟨3, 4, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨7, 8, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩]⟩
public theorem link : Link 31 t031 t032 := ⟨962, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 2, 88), (true, 3, 164), (true, 4, 48), (true, 8, 64), (true, 12, 52), (false, 4, 14), (false, 8, 8), (false, 12, 10), (false, 16, 12), (false, 20, 10), (false, 24, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t032 32 joint q u) = true := by decide +kernel
end Check032

end Erdos197Density.Rows.CompleteBatch

module
public import Erdos197Density.Rows.CompleteBatch.Data.Table016
import all Erdos197Density.Rows.CompleteBatch.Data.Table016
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table015
import all Erdos197Density.Rows.CompleteBatch.Data.Table015
import Erdos197Density.Rows.CompleteBatch.Data.Check008

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check016
-- Binary input SHA-256 a8f1d691887915c54d1ab51b987860197b22d973e82bd3e8d41b37149520dfc1
nat_blobs "Check016.bin" [keep0 : 40, m0_1 : 40, m0_2 : 40, m0_4 : 40, m0_8 : 40, m0_16 : 40, m0_32 : 40, m0_64 : 40, m0_128 : 40, keep1 : 40, m1_1 : 40, m1_2 : 40, m1_4 : 40, m1_8 : 40, m1_16 : 40, m1_32 : 40, m1_64 : 40, m1_128 : 40]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 16, unpackEdges 15 0xf0801080f0a0f0c0f0e0d0e0b0c090a0708070605060304030201020100⟩, ⟨1, 2, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨3, 4, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 16, unpackEdges 15 0xf0801080f0a0f0c0f0e0d0e0b0c090a0708070605060304030201020100⟩, ⟨1, 2, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨3, 4, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩]⟩
public theorem link : Link 15 t015 t016 := ⟨190, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 1, 88), (true, 2, 48), (true, 3, 68), (true, 4, 52), (false, 2, 14), (false, 4, 8), (false, 6, 10), (false, 8, 10), (false, 10, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t016 16 joint q u) = true := by decide +kernel
end Check016

end Erdos197Density.Rows.CompleteBatch

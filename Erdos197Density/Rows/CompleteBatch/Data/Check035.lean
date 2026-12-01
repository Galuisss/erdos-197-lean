module
public import Erdos197Density.Rows.CompleteBatch.Data.Table035
import all Erdos197Density.Rows.CompleteBatch.Data.Table035
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table034
import all Erdos197Density.Rows.CompleteBatch.Data.Table034
import Erdos197Density.Rows.CompleteBatch.Data.Check027

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check035
-- Binary input SHA-256 62869c852c97c7dfcde37da0d00e5892565e96dfd802a299fc19815e85d1b002
nat_blobs "Check035.bin" [keep0 : 274, m0_1 : 274, m0_2 : 274, m0_4 : 274, m0_8 : 274, m0_16 : 274, m0_32 : 274, m0_64 : 274, m0_128 : 274, m0_256 : 274, m0_512 : 274, keep1 : 274, m1_1 : 274, m1_2 : 274, m1_4 : 274, m1_8 : 274, m1_16 : 274, m1_32 : 274, m1_64 : 274, m1_128 : 274, m1_256 : 274, m1_512 : 274]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 35, unpackEdges 31 0x112211001322130415221508172219221b221d221f22212221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040304030201020100⟩, ⟨0, 2, 18, unpackEdges 17 0x110a030a110c110e11100f100d0e0b0c090a09080708050605040304030201020100⟩, ⟨2, 4, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨2, 8, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 35, unpackEdges 31 0x112211001322130415221508172219221b221d221f22212221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040304030201020100⟩, ⟨0, 2, 18, unpackEdges 17 0x110a030a110c110e11100f100d0e0b0c090a09080708050605040304030201020100⟩, ⟨2, 4, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨2, 8, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩]⟩
public theorem link : Link 34 t034 t035 := ⟨1172, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 2, 100), (true, 3, 184), (true, 4, 52), (true, 8, 64), (true, 12, 52), (true, 16, 40), (false, 8, 8), (false, 16, 12), (false, 20, 10), (false, 24, 8), (false, 32, 4)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t035 35 joint q u) = true := by decide +kernel
end Check035

end Erdos197Density.Rows.CompleteBatch

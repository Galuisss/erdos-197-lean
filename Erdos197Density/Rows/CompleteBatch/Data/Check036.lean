module
public import Erdos197Density.Rows.CompleteBatch.Data.Table036
import all Erdos197Density.Rows.CompleteBatch.Data.Table036
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table035
import all Erdos197Density.Rows.CompleteBatch.Data.Table035
import Erdos197Density.Rows.CompleteBatch.Data.Check028

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check036
-- Binary input SHA-256 354ac9d71c409def029c54f4cab65676f52ceb25c470a72ab5177d60c78d3b36
nat_blobs "Check036.bin" [keep0 : 293, m0_1 : 293, m0_2 : 293, m0_4 : 293, m0_8 : 293, m0_16 : 293, m0_32 : 293, m0_64 : 293, m0_128 : 293, m0_256 : 293, m0_512 : 293, m0_1024 : 293, keep1 : 293, m1_1 : 293, m1_2 : 293, m1_4 : 293, m1_8 : 293, m1_16 : 293, m1_32 : 293, m1_64 : 293, m1_128 : 293, m1_256 : 293, m1_512 : 293, m1_1024 : 293]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 36, unpackEdges 32 0x2312011223140514231609162318231a231c231e2320232221221f201d1e1b1c191a17181516131411120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨1, 2, 18, unpackEdges 17 0x110a030a110c110e11100f100d0e0b0c090a09080708050605040304030201020100⟩, ⟨3, 4, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨3, 8, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 36, unpackEdges 32 0x2312011223140514231609162318231a231c231e2320232221221f201d1e1b1c191a17181516131411120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨1, 2, 18, unpackEdges 17 0x110a030a110c110e11100f100d0e0b0c090a09080708050605040304030201020100⟩, ⟨3, 4, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨3, 8, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩]⟩
public theorem link : Link 35 t035 t036 := ⟨1258, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 2, 100), (true, 4, 52), (true, 8, 52), (true, 12, 48), (true, 16, 36), (false, 8, 8), (false, 16, 10), (false, 20, 10), (false, 24, 8), (false, 32, 4)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t036 36 joint q u) = true := by decide +kernel
end Check036

end Erdos197Density.Rows.CompleteBatch

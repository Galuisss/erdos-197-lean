module
public import Erdos197Density.Rows.CompleteBatch.Data.Table040
import all Erdos197Density.Rows.CompleteBatch.Data.Table040
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table039
import all Erdos197Density.Rows.CompleteBatch.Data.Table039
import Erdos197Density.Rows.CompleteBatch.Data.Check032

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check040
-- Binary input SHA-256 934711edd25e974bebc9bdfb77900c0c5686958313a06eddc0282e25725f2fc1
nat_blobs "Check040.bin" [keep0 : 409, m0_1 : 409, m0_2 : 409, m0_4 : 409, m0_8 : 409, m0_16 : 409, m0_32 : 409, m0_64 : 409, m0_128 : 409, m0_256 : 409, m0_512 : 409, m0_1024 : 409, keep1 : 409, m1_1 : 409, m1_2 : 409, m1_4 : 409, m1_8 : 409, m1_16 : 409, m1_32 : 409, m1_64 : 409, m1_128 : 409, m1_256 : 409, m1_512 : 409, m1_1024 : 409]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 40, unpackEdges 34 0x271401142716051627180918271a271c271e27202722272427262526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 20, unpackEdges 19 0x130a010a130c050c130e1310131211120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨3, 4, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨7, 8, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 40, unpackEdges 34 0x271401142716051627180918271a271c271e27202722272427262526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 20, unpackEdges 19 0x130a010a130c050c130e1310131211120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨3, 4, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨7, 8, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩]⟩
public theorem link : Link 39 t039 t040 := ⟨1787, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 2, 112), (true, 4, 56), (true, 8, 64), (true, 16, 56), (false, 8, 8), (false, 16, 12), (false, 32, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t040 40 joint q u) = true := by decide +kernel
end Check040

end Erdos197Density.Rows.CompleteBatch

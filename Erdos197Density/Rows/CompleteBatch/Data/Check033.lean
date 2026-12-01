module
public import Erdos197Density.Rows.CompleteBatch.Data.Table033
import all Erdos197Density.Rows.CompleteBatch.Data.Table033
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table032
import all Erdos197Density.Rows.CompleteBatch.Data.Table032
import Erdos197Density.Rows.CompleteBatch.Data.Check025

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check033
-- Binary input SHA-256 1d9f3b062555f2d0b6c535a1ba30cfb564532fcea45d892ebd27778f4d192dee
nat_blobs "Check033.bin" [keep0 : 241, m0_1 : 241, m0_2 : 241, m0_4 : 241, m0_8 : 241, m0_16 : 241, m0_32 : 241, m0_64 : 241, m0_128 : 241, m0_256 : 241, m0_512 : 241, keep1 : 241, m1_1 : 241, m1_2 : 241, m1_4 : 241, m1_8 : 241, m1_16 : 241, m1_32 : 241, m1_64 : 241, m1_128 : 241, m1_256 : 241, m1_512 : 241]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 33, unpackEdges 29 0x11201102132013061520150a172019201b201d201f201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040304030201020100⟩, ⟨0, 2, 17, unpackEdges 16 0x91009020b100d100f100f0e0d0c0b0a09080708070605040304030201020100⟩, ⟨0, 4, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨0, 8, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 33, unpackEdges 29 0x11201102132013061520150a172019201b201d201f201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040304030201020100⟩, ⟨0, 2, 17, unpackEdges 16 0x91009020b100d100f100f0e0d0c0b0a09080708070605040304030201020100⟩, ⟨0, 4, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨0, 8, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩]⟩
public theorem link : Link 32 t032 t033 := ⟨1022, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 2, 96), (true, 3, 176), (true, 4, 48), (true, 8, 64), (true, 12, 52), (false, 8, 8), (false, 16, 12), (false, 20, 10), (false, 24, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t033 33 joint q u) = true := by decide +kernel
end Check033

end Erdos197Density.Rows.CompleteBatch

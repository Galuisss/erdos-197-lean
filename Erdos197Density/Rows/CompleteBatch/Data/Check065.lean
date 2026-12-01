module
public import Erdos197Density.Rows.CompleteBatch.Data.Table065
import all Erdos197Density.Rows.CompleteBatch.Data.Table065
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table064
import all Erdos197Density.Rows.CompleteBatch.Data.Table064
import Erdos197Density.Rows.CompleteBatch.Data.Check057

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check065
-- Binary input SHA-256 f871e1363fb386adcc63722f08971f54cf9480301a007b5f9b100f0413506048
nat_blobs "Check065.bin" [keep0 : 1167, m0_1 : 1167, m0_2 : 1167, m0_4 : 1167, m0_8 : 1167, m0_16 : 1167, m0_32 : 1167, m0_64 : 1167, m0_128 : 1167, m0_256 : 1167, m0_512 : 1167, m0_1024 : 1167, m0_2048 : 1167, m0_4096 : 1167, keep1 : 1167, m1_1 : 1167, m1_2 : 1167, m1_4 : 1167, m1_8 : 1167, m1_16 : 1167, m1_32 : 1167, m1_64 : 1167, m1_128 : 1167, m1_256 : 1167, m1_512 : 1167, m1_1024 : 1167, m1_2048 : 1167, m1_4096 : 1167]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 65, unpackEdges 54 0x21402102234023062540250a2740270e294029122b402d402f40314033403540374039403b403d403f403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 33, unpackEdges 29 0x11201102132013061520150a172019201b201d201f201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040304030201020100⟩, ⟨0, 4, 17, unpackEdges 16 0x91009020b100d100f100f0e0d0c0b0a09080708070605040304030201020100⟩, ⟨0, 8, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨0, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩, ⟨4096, m0_4096⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 65, unpackEdges 54 0x21402102234023062540250a2740270e294029122b402d402f40314033403540374039403b403d403f403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 33, unpackEdges 29 0x11201102132013061520150a172019201b201d201f201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040304030201020100⟩, ⟨0, 4, 17, unpackEdges 16 0x91009020b100d100f100f0e0d0c0b0a09080708070605040304030201020100⟩, ⟨0, 8, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨0, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩, ⟨4096, m1_4096⟩]⟩
public theorem link : Link 64 t064 t065 := ⟨4806, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 96), (true, 6, 176), (true, 24, 52), (false, 16, 8), (false, 32, 12), (false, 40, 10)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t065 65 joint q u) = true := by decide +kernel
end Check065

end Erdos197Density.Rows.CompleteBatch

module
public import Erdos197Density.Rows.CompleteBatch.Data.Table045
import all Erdos197Density.Rows.CompleteBatch.Data.Table045
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table044
import all Erdos197Density.Rows.CompleteBatch.Data.Table044
import Erdos197Density.Rows.CompleteBatch.Data.Check037

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check045
-- Binary input SHA-256 76224e4afdb49ce47d6be2281dd8b31ee21f8162c01965a9a14d60c15e645302
nat_blobs "Check045.bin" [keep0 : 573, m0_1 : 573, m0_2 : 573, m0_4 : 573, m0_8 : 573, m0_16 : 573, m0_32 : 573, m0_64 : 573, m0_128 : 573, m0_256 : 573, m0_512 : 573, m0_1024 : 573, m0_2048 : 573, keep1 : 573, m1_1 : 573, m1_2 : 573, m1_4 : 573, m1_8 : 573, m1_16 : 573, m1_32 : 573, m1_64 : 573, m1_128 : 573, m1_256 : 573, m1_512 : 573, m1_1024 : 573, m1_2048 : 573]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 45, unpackEdges 38 0x172c1702192c19061b2c1b0a1d2c1d0e1f2c212c232c252c272c292c2b2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 23, unpackEdges 23 0xb160b000d160d040f161116131615161514131211100f0e0d0c0b0a090807080706050605040304030201020100⟩, ⟨0, 4, 12, unpackEdges 12 0xb0601060b080b0a090a0708050605040304030201020100⟩, ⟨4, 8, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 45, unpackEdges 38 0x172c1702192c19061b2c1b0a1d2c1d0e1f2c212c232c252c272c292c2b2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 23, unpackEdges 23 0xb160b000d160d040f161116131615161514131211100f0e0d0c0b0a090807080706050605040304030201020100⟩, ⟨0, 4, 12, unpackEdges 12 0xb0601060b080b0a090a0708050605040304030201020100⟩, ⟨4, 8, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩]⟩
public theorem link : Link 44 t044 t045 := ⟨2434, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 64), (true, 8, 52), (true, 12, 68), (true, 16, 60), (false, 8, 10), (false, 16, 10), (false, 32, 10), (false, 40, 6)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t045 45 joint q u) = true := by decide +kernel
end Check045

end Erdos197Density.Rows.CompleteBatch

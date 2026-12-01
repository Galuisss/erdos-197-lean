module
public import Erdos197Density.Rows.CompleteBatch.Data.Table053
import all Erdos197Density.Rows.CompleteBatch.Data.Table053
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table052
import all Erdos197Density.Rows.CompleteBatch.Data.Table052
import Erdos197Density.Rows.CompleteBatch.Data.Check045

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check053
-- Binary input SHA-256 c19017f75024a45cd390d498db033482bbea93fde20918d0ed3e9ec609592293
nat_blobs "Check053.bin" [keep0 : 803, m0_1 : 803, m0_2 : 803, m0_4 : 803, m0_8 : 803, m0_16 : 803, m0_32 : 803, m0_64 : 803, m0_128 : 803, m0_256 : 803, m0_512 : 803, m0_1024 : 803, m0_2048 : 803, keep1 : 803, m1_1 : 803, m1_2 : 803, m1_4 : 803, m1_8 : 803, m1_16 : 803, m1_32 : 803, m1_64 : 803, m1_128 : 803, m1_256 : 803, m1_512 : 803, m1_1024 : 803, m1_2048 : 803]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 53, unpackEdges 44 0x1b341b021d341d061f341f0a2134210e23342534273429342b342d342f3431343334333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 27, unpackEdges 27 0xd1a0d000f1a0f04111a1108131a151a171a191a191817161514131211100f0e0d0c0b0a090a09080706050605040304030201020100⟩, ⟨0, 4, 14, unpackEdges 14 0xd0803080d0a0d0c0b0c090a07080706050605040304030201020100⟩, ⟨4, 8, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨4, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 53, unpackEdges 44 0x1b341b021d341d061f341f0a2134210e23342534273429342b342d342f3431343334333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 27, unpackEdges 27 0xd1a0d000f1a0f04111a1108131a151a171a191a191817161514131211100f0e0d0c0b0a090a09080706050605040304030201020100⟩, ⟨0, 4, 14, unpackEdges 14 0xd0803080d0a0d0c0b0c090a07080706050605040304030201020100⟩, ⟨4, 8, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨4, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩]⟩
public theorem link : Link 52 t052 t053 := ⟨3290, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 76), (true, 6, 136), (true, 8, 52), (true, 12, 80), (true, 24, 44), (false, 8, 12), (false, 16, 10), (false, 24, 12), (false, 32, 12), (false, 40, 8), (false, 48, 6)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t053 53 joint q u) = true := by decide +kernel
end Check053

end Erdos197Density.Rows.CompleteBatch

module
public import Erdos197Density.Rows.CompleteBatch.Data.Table054
import all Erdos197Density.Rows.CompleteBatch.Data.Table054
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table053
import all Erdos197Density.Rows.CompleteBatch.Data.Table053
import Erdos197Density.Rows.CompleteBatch.Data.Check046

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check054
-- Binary input SHA-256 fb8b83ac3dfd2324865ad5cb755c280921e061f4f041073d78a62f842056ca5c
nat_blobs "Check054.bin" [keep0 : 823, m0_1 : 823, m0_2 : 823, m0_4 : 823, m0_8 : 823, m0_16 : 823, m0_32 : 823, m0_64 : 823, m0_128 : 823, m0_256 : 823, m0_512 : 823, m0_1024 : 823, m0_2048 : 823, keep1 : 823, m1_1 : 823, m1_2 : 823, m1_4 : 823, m1_8 : 823, m1_16 : 823, m1_32 : 823, m1_64 : 823, m1_128 : 823, m1_256 : 823, m1_512 : 823, m1_1024 : 823, m1_2048 : 823]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 54, unpackEdges 45 0x351c031c351e071e35200b2035220f22352435263528352a352c352e353035323534333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 27, unpackEdges 27 0xd1a0d000f1a0f04111a1108131a151a171a191a191817161514131211100f0e0d0c0b0a090a09080706050605040304030201020100⟩, ⟨1, 4, 14, unpackEdges 14 0xd0803080d0a0d0c0b0c090a07080706050605040304030201020100⟩, ⟨5, 8, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨5, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 54, unpackEdges 45 0x351c031c351e071e35200b2035220f22352435263528352a352c352e353035323534333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 27, unpackEdges 27 0xd1a0d000f1a0f04111a1108131a151a171a191a191817161514131211100f0e0d0c0b0a090a09080706050605040304030201020100⟩, ⟨1, 4, 14, unpackEdges 14 0xd0803080d0a0d0c0b0c090a07080706050605040304030201020100⟩, ⟨5, 8, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨5, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩]⟩
public theorem link : Link 53 t053 t054 := ⟨3384, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 76), (true, 6, 136), (true, 8, 52), (true, 12, 80), (true, 24, 44), (false, 8, 12), (false, 16, 10), (false, 24, 12), (false, 32, 12), (false, 40, 8), (false, 48, 6)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t054 54 joint q u) = true := by decide +kernel
end Check054

end Erdos197Density.Rows.CompleteBatch

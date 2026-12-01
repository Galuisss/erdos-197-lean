module
public import Erdos197Density.Rows.CompleteBatch.Data.Table055
import all Erdos197Density.Rows.CompleteBatch.Data.Table055
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table054
import all Erdos197Density.Rows.CompleteBatch.Data.Table054
import Erdos197Density.Rows.CompleteBatch.Data.Check047

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check055
-- Binary input SHA-256 72f67e89e49f3f310a6da7ff2f8beb2cb6901414a2244d6db0dc1589bd0666eb
nat_blobs "Check055.bin" [keep0 : 846, m0_1 : 846, m0_2 : 846, m0_4 : 846, m0_8 : 846, m0_16 : 846, m0_32 : 846, m0_64 : 846, m0_128 : 846, m0_256 : 846, m0_512 : 846, m0_1024 : 846, m0_2048 : 846, keep1 : 846, m1_1 : 846, m1_2 : 846, m1_4 : 846, m1_8 : 846, m1_16 : 846, m1_32 : 846, m1_64 : 846, m1_128 : 846, m1_256 : 846, m1_512 : 846, m1_1024 : 846, m1_2048 : 846]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 55, unpackEdges 47 0x1b361b001d361d041f361f082136210c233623102536273629362b362d362f363136333635363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 28, unpackEdges 25 0x1b0e010e1b1005101b121b141b161b181b1a191a17181516131411120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨2, 4, 14, unpackEdges 14 0xd0803080d0a0d0c0b0c090a07080706050605040304030201020100⟩, ⟨6, 8, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨6, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 55, unpackEdges 47 0x1b361b001d361d041f361f082136210c233623102536273629362b362d362f363136333635363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 28, unpackEdges 25 0x1b0e010e1b1005101b121b141b161b181b1a191a17181516131411120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨2, 4, 14, unpackEdges 14 0xd0803080d0a0d0c0b0c090a07080706050605040304030201020100⟩, ⟨6, 8, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨6, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩]⟩
public theorem link : Link 54 t054 t055 := ⟨3504, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 76), (true, 8, 48), (true, 12, 80), (true, 24, 44), (false, 8, 12), (false, 16, 8), (false, 24, 12), (false, 32, 12), (false, 40, 8), (false, 48, 6)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t055 55 joint q u) = true := by decide +kernel
end Check055

end Erdos197Density.Rows.CompleteBatch

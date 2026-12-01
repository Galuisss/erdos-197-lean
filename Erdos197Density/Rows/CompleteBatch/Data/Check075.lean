module
public import Erdos197Density.Rows.CompleteBatch.Data.Table075
import all Erdos197Density.Rows.CompleteBatch.Data.Table075
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table074
import all Erdos197Density.Rows.CompleteBatch.Data.Table074
import Erdos197Density.Rows.CompleteBatch.Data.Check067

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check075
-- Binary input SHA-256 2cd7af3944149c8367ba3a0ed61e155667ead7729e87d5d1f20d75a2770c4ee7
nat_blobs "Check075.bin" [keep0 : 1657, m0_1 : 1657, m0_2 : 1657, m0_4 : 1657, m0_8 : 1657, m0_16 : 1657, m0_32 : 1657, m0_64 : 1657, m0_128 : 1657, m0_256 : 1657, m0_512 : 1657, m0_1024 : 1657, m0_2048 : 1657, m0_4096 : 1657, keep1 : 1657, m1_1 : 1657, m1_2 : 1657, m1_4 : 1657, m1_8 : 1657, m1_16 : 1657, m1_32 : 1657, m1_64 : 1657, m1_128 : 1657, m1_256 : 1657, m1_512 : 1657, m1_1024 : 1657, m1_2048 : 1657, m1_4096 : 1657]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 75, unpackEdges 64 0x254a2500274a2704294a29082b4a2b0c2d4a2d102f4a2f14314a3118334a354a374a394a3b4a3d4a3f4a414a434a454a474a494a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 38, unpackEdges 32 0x251403142516071625180b18251a251c251e252025222524232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨2, 4, 19, unpackEdges 19 0x91209000b120b040d120f12111211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨2, 8, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨10, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩, ⟨4096, m0_4096⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 75, unpackEdges 64 0x254a2500274a2704294a29082b4a2b0c2d4a2d102f4a2f14314a3118334a354a374a394a3b4a3d4a3f4a414a434a454a474a494a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 38, unpackEdges 32 0x251403142516071625180b18251a251c251e252025222524232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨2, 4, 19, unpackEdges 19 0x91209000b120b040d120f12111211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨2, 8, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨10, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩, ⟨4096, m1_4096⟩]⟩
public theorem link : Link 74 t074 t075 := ⟨6926, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 108), (true, 16, 64), (false, 16, 8), (false, 32, 12), (false, 40, 12)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t075 75 joint q u) = true := by decide +kernel
end Check075

end Erdos197Density.Rows.CompleteBatch

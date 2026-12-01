module
public import Erdos197Density.Rows.CompleteBatch.Data.Table069
import all Erdos197Density.Rows.CompleteBatch.Data.Table069
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table068
import all Erdos197Density.Rows.CompleteBatch.Data.Table068
import Erdos197Density.Rows.CompleteBatch.Data.Check061

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check069
-- Binary input SHA-256 50be748eb96155387f27ca128f2ff498daede3850f2285d2bbfaca28ac49dca4
nat_blobs "Check069.bin" [keep0 : 1324, m0_1 : 1324, m0_2 : 1324, m0_4 : 1324, m0_8 : 1324, m0_16 : 1324, m0_32 : 1324, m0_64 : 1324, m0_128 : 1324, m0_256 : 1324, m0_512 : 1324, m0_1024 : 1324, m0_2048 : 1324, m0_4096 : 1324, keep1 : 1324, m1_1 : 1324, m1_2 : 1324, m1_4 : 1324, m1_8 : 1324, m1_16 : 1324, m1_32 : 1324, m1_64 : 1324, m1_128 : 1324, m1_256 : 1324, m1_512 : 1324, m1_1024 : 1324, m1_2048 : 1324, m1_4096 : 1324]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 69, unpackEdges 58 0x23442302254425062744270a2944290e2b442b122d442d162f44314433443544374439443b443d443f4441444344434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 35, unpackEdges 31 0x112211001322130415221508172219221b221d221f22212221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040304030201020100⟩, ⟨0, 4, 18, unpackEdges 17 0x110a030a110c110e11100f100d0e0b0c090a09080708050605040304030201020100⟩, ⟨4, 8, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨4, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩, ⟨4096, m0_4096⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 69, unpackEdges 58 0x23442302254425062744270a2944290e2b442b122d442d162f44314433443544374439443b443d443f4441444344434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 35, unpackEdges 31 0x112211001322130415221508172219221b221d221f22212221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040304030201020100⟩, ⟨0, 4, 18, unpackEdges 17 0x110a030a110c110e11100f100d0e0b0c090a09080708050605040304030201020100⟩, ⟨4, 8, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨4, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩, ⟨4096, m1_4096⟩]⟩
public theorem link : Link 68 t068 t069 := ⟨5464, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 100), (true, 6, 184), (true, 8, 52), (true, 24, 52), (false, 16, 8), (false, 32, 12), (false, 40, 10)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t069 69 joint q u) = true := by decide +kernel
end Check069

end Erdos197Density.Rows.CompleteBatch

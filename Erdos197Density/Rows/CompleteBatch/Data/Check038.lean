module
public import Erdos197Density.Rows.CompleteBatch.Data.Table038
import all Erdos197Density.Rows.CompleteBatch.Data.Table038
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table037
import all Erdos197Density.Rows.CompleteBatch.Data.Table037
import Erdos197Density.Rows.CompleteBatch.Data.Check030

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check038
-- Binary input SHA-256 0e1f4443628ed7a5a0a3069681697aff1b07b3f70303ab0d87b39a40989a9759
nat_blobs "Check038.bin" [keep0 : 344, m0_1 : 344, m0_2 : 344, m0_4 : 344, m0_8 : 344, m0_16 : 344, m0_32 : 344, m0_64 : 344, m0_128 : 344, m0_256 : 344, m0_512 : 344, m0_1024 : 344, keep1 : 344, m1_1 : 344, m1_2 : 344, m1_4 : 344, m1_8 : 344, m1_16 : 344, m1_32 : 344, m1_64 : 344, m1_128 : 344, m1_256 : 344, m1_512 : 344, m1_1024 : 344]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 38, unpackEdges 32 0x251403142516071625180b18251a251c251e252025222524232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 19, unpackEdges 19 0x91209000b120b040d120f12111211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨1, 4, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨5, 8, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 38, unpackEdges 32 0x251403142516071625180b18251a251c251e252025222524232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 19, unpackEdges 19 0x91209000b120b040d120f12111211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨1, 4, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨5, 8, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩]⟩
public theorem link : Link 37 t037 t038 := ⟨1505, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 2, 108), (true, 4, 56), (true, 8, 64), (false, 8, 8), (false, 16, 12), (false, 20, 12), (false, 32, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t038 38 joint q u) = true := by decide +kernel
end Check038

end Erdos197Density.Rows.CompleteBatch

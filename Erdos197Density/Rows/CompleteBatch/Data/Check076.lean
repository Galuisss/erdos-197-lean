module
public import Erdos197Density.Rows.CompleteBatch.Data.Table076
import all Erdos197Density.Rows.CompleteBatch.Data.Table076
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table075
import all Erdos197Density.Rows.CompleteBatch.Data.Table075
import Erdos197Density.Rows.CompleteBatch.Data.Check068

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check076
-- Binary input SHA-256 bda96b4173393ec18951dfb91f755e75fa6c0a00a330abb9869abeb3fe1d9145
nat_blobs "Check076.bin" [keep0 : 1732, m0_1 : 1732, m0_2 : 1732, m0_4 : 1732, m0_8 : 1732, m0_16 : 1732, m0_32 : 1732, m0_64 : 1732, m0_128 : 1732, m0_256 : 1732, m0_512 : 1732, m0_1024 : 1732, m0_2048 : 1732, m0_4096 : 1732, keep1 : 1732, m1_1 : 1732, m1_2 : 1732, m1_4 : 1732, m1_8 : 1732, m1_16 : 1732, m1_32 : 1732, m1_64 : 1732, m1_128 : 1732, m1_256 : 1732, m1_512 : 1732, m1_1024 : 1732, m1_2048 : 1732, m1_4096 : 1732]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 76, unpackEdges 64 0x4b2601264b2805284b2a092a4b2c0d2c4b2e112e4b3015304b324b344b364b384b3a4b3c4b3e4b404b424b444b464b484b4a494a47484546434441423f403d3e3b3c393a37383536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 38, unpackEdges 32 0x251403142516071625180b18251a251c251e252025222524232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨3, 4, 19, unpackEdges 19 0x91209000b120b040d120f12111211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨3, 8, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨11, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩, ⟨4096, m0_4096⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 76, unpackEdges 64 0x4b2601264b2805284b2a092a4b2c0d2c4b2e112e4b3015304b324b344b364b384b3a4b3c4b3e4b404b424b444b464b484b4a494a47484546434441423f403d3e3b3c393a37383536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 38, unpackEdges 32 0x251403142516071625180b18251a251c251e252025222524232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨3, 4, 19, unpackEdges 19 0x91209000b120b040d120f12111211100f0e0d0c0b0a09080706050605040304030201020100⟩, ⟨3, 8, 10, unpackEdges 9 0x90609080708050605040304030201020100⟩, ⟨11, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩, ⟨4096, m1_4096⟩]⟩
public theorem link : Link 75 t075 t076 := ⟨7247, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 108), (true, 16, 64), (false, 16, 8), (false, 32, 12)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t076 76 joint q u) = true := by decide +kernel
end Check076

end Erdos197Density.Rows.CompleteBatch

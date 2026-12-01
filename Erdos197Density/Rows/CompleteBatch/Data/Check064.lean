module
public import Erdos197Density.Rows.CompleteBatch.Data.Table064
import all Erdos197Density.Rows.CompleteBatch.Data.Table064
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table063
import all Erdos197Density.Rows.CompleteBatch.Data.Table063
import Erdos197Density.Rows.CompleteBatch.Data.Check056

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check064
-- Binary input SHA-256 002e23424d271828f9b761260de506039e0bedbb7b5871e9bfd2ee29b236d161
nat_blobs "Check064.bin" [keep0 : 1120, m0_1 : 1120, m0_2 : 1120, m0_4 : 1120, m0_8 : 1120, m0_16 : 1120, m0_32 : 1120, m0_64 : 1120, m0_128 : 1120, m0_256 : 1120, m0_512 : 1120, m0_1024 : 1120, m0_2048 : 1120, m0_4096 : 1120, keep1 : 1120, m1_1 : 1120, m1_2 : 1120, m1_4 : 1120, m1_8 : 1120, m1_16 : 1120, m1_32 : 1120, m1_64 : 1120, m1_128 : 1120, m1_256 : 1120, m1_512 : 1120, m1_1024 : 1120, m1_2048 : 1120, m1_4096 : 1120]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 64, unpackEdges 54 0x3f2001203f2205223f2409243f260d263f2811283f2a3f2c3f2e3f303f323f343f363f383f3a3f3c3f3e3d3e3b3c393a37383536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 32, unpackEdges 29 0x1f1001101f1205121f1409141f161f181f1a1f1c1f1e1d1e1b1c191a17181516131411120f100d0e0b0c090a0708070605060304030201020100⟩, ⟨3, 4, 16, unpackEdges 15 0xf0801080f0a0f0c0f0e0d0e0b0c090a0708070605060304030201020100⟩, ⟨7, 8, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨15, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩, ⟨4096, m0_4096⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 64, unpackEdges 54 0x3f2001203f2205223f2409243f260d263f2811283f2a3f2c3f2e3f303f323f343f363f383f3a3f3c3f3e3d3e3b3c393a37383536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 32, unpackEdges 29 0x1f1001101f1205121f1409141f161f181f1a1f1c1f1e1d1e1b1c191a17181516131411120f100d0e0b0c090a0708070605060304030201020100⟩, ⟨3, 4, 16, unpackEdges 15 0xf0801080f0a0f0c0f0e0d0e0b0c090a0708070605060304030201020100⟩, ⟨7, 8, 8, unpackEdges 8 0x7040104070605060304030201020100⟩, ⟨15, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩, ⟨4096, m1_4096⟩]⟩
public theorem link : Link 63 t063 t064 := ⟨4666, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 88), (true, 6, 164), (true, 16, 64), (true, 24, 52), (false, 16, 8), (false, 24, 10), (false, 32, 12), (false, 40, 10), (false, 48, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t064 64 joint q u) = true := by decide +kernel
end Check064

end Erdos197Density.Rows.CompleteBatch

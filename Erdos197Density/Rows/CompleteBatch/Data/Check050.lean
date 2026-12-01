module
public import Erdos197Density.Rows.CompleteBatch.Data.Table050
import all Erdos197Density.Rows.CompleteBatch.Data.Table050
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table049
import all Erdos197Density.Rows.CompleteBatch.Data.Table049
import Erdos197Density.Rows.CompleteBatch.Data.Check042

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check050
-- Binary input SHA-256 64a7317c70ed6df2dabf979b60065bd451a6cd76054b312e6b54d335e78b840f
nat_blobs "Check050.bin" [keep0 : 752, m0_1 : 752, m0_2 : 752, m0_4 : 752, m0_8 : 752, m0_16 : 752, m0_32 : 752, m0_64 : 752, m0_128 : 752, m0_256 : 752, m0_512 : 752, m0_1024 : 752, m0_2048 : 752, keep1 : 752, m1_1 : 752, m1_2 : 752, m1_4 : 752, m1_8 : 752, m1_16 : 752, m1_32 : 752, m1_64 : 752, m1_128 : 752, m1_256 : 752, m1_512 : 752, m1_1024 : 752, m1_2048 : 752]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 50, unpackEdges 42 0x311a031a311c071c311e0b1e31200f203122312431263128312a312c312e31302f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 25, unpackEdges 23 0xd180d020f180f06111813181518171817161514131211100f0e0d0c0b0a09080708070605040304030201020100⟩, ⟨1, 4, 13, unpackEdges 13 0x70c0702090c0b0c0b0a09080706050605040304030201020100⟩, ⟨1, 8, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨1, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 50, unpackEdges 42 0x311a031a311c071c311e0b1e31200f203122312431263128312a312c312e31302f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 25, unpackEdges 23 0xd180d020f180f06111813181518171817161514131211100f0e0d0c0b0a09080708070605040304030201020100⟩, ⟨1, 4, 13, unpackEdges 13 0x70c0702090c0b0c0b0a09080706050605040304030201020100⟩, ⟨1, 8, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨1, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩]⟩
public theorem link : Link 49 t049 t050 := ⟨3061, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 72), (true, 8, 52), (true, 12, 80), (false, 8, 12), (false, 16, 10), (false, 24, 12), (false, 32, 12), (false, 40, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t050 50 joint q u) = true := by decide +kernel
end Check050

end Erdos197Density.Rows.CompleteBatch

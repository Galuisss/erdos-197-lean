module
public import Erdos197Density.Rows.CompleteBatch.Data.Table068
import all Erdos197Density.Rows.CompleteBatch.Data.Table068
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table067
import all Erdos197Density.Rows.CompleteBatch.Data.Table067
import Erdos197Density.Rows.CompleteBatch.Data.Check060

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check068
-- Binary input SHA-256 36e52b12310c15cb8fe13bac4e5877ac0a0f679df930ead29559627859452d74
nat_blobs "Check068.bin" [keep0 : 1280, m0_1 : 1280, m0_2 : 1280, m0_4 : 1280, m0_8 : 1280, m0_16 : 1280, m0_32 : 1280, m0_64 : 1280, m0_128 : 1280, m0_256 : 1280, m0_512 : 1280, m0_1024 : 1280, m0_2048 : 1280, m0_4096 : 1280, keep1 : 1280, m1_1 : 1280, m1_2 : 1280, m1_4 : 1280, m1_8 : 1280, m1_16 : 1280, m1_32 : 1280, m1_64 : 1280, m1_128 : 1280, m1_256 : 1280, m1_512 : 1280, m1_1024 : 1280, m1_2048 : 1280, m1_4096 : 1280]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 68, unpackEdges 58 0x43220122432405244326092643280d28432a112a432c152c432e43304332433443364338433a433c433e4340434241423f403d3e3b3c393a37383536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 34, unpackEdges 29 0x211203122114071421162118211a211c211e21201f201d1e1b1c191a17181516131411120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨3, 4, 17, unpackEdges 16 0x91009020b100d100f100f0e0d0c0b0a09080708070605040304030201020100⟩, ⟨3, 8, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨3, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩, ⟨4096, m0_4096⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 68, unpackEdges 58 0x43220122432405244326092643280d28432a112a432c152c432e43304332433443364338433a433c433e4340434241423f403d3e3b3c393a37383536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 34, unpackEdges 29 0x211203122114071421162118211a211c211e21201f201d1e1b1c191a17181516131411120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨3, 4, 17, unpackEdges 16 0x91009020b100d100f100f0e0d0c0b0a09080708070605040304030201020100⟩, ⟨3, 8, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨3, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩, ⟨4096, m1_4096⟩]⟩
public theorem link : Link 67 t067 t068 := ⟨5294, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 96), (true, 6, 176), (true, 24, 52), (false, 16, 8), (false, 32, 12), (false, 40, 10), (false, 48, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t068 68 joint q u) = true := by decide +kernel
end Check068

end Erdos197Density.Rows.CompleteBatch

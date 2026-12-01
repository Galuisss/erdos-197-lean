module
public import Erdos197Density.Rows.CompleteBatch.Data.Table034
import all Erdos197Density.Rows.CompleteBatch.Data.Table034
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table033
import all Erdos197Density.Rows.CompleteBatch.Data.Table033
import Erdos197Density.Rows.CompleteBatch.Data.Check026

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check034
-- Binary input SHA-256 ff2546cf06d4ad826538de1eb00f7e5ed0655a99c7a58f9d9bd69c703945b530
nat_blobs "Check034.bin" [keep0 : 256, m0_1 : 256, m0_2 : 256, m0_4 : 256, m0_8 : 256, m0_16 : 256, m0_32 : 256, m0_64 : 256, m0_128 : 256, m0_256 : 256, m0_512 : 256, keep1 : 256, m1_1 : 256, m1_2 : 256, m1_4 : 256, m1_8 : 256, m1_16 : 256, m1_32 : 256, m1_64 : 256, m1_128 : 256, m1_256 : 256, m1_512 : 256]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 34, unpackEdges 29 0x211203122114071421162118211a211c211e21201f201d1e1b1c191a17181516131411120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨1, 2, 17, unpackEdges 16 0x91009020b100d100f100f0e0d0c0b0a09080708070605040304030201020100⟩, ⟨1, 4, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨1, 8, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 34, unpackEdges 29 0x211203122114071421162118211a211c211e21201f201d1e1b1c191a17181516131411120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨1, 2, 17, unpackEdges 16 0x91009020b100d100f100f0e0d0c0b0a09080708070605040304030201020100⟩, ⟨1, 4, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨1, 8, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩]⟩
public theorem link : Link 33 t033 t034 := ⟨1096, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 2, 96), (true, 3, 176), (true, 4, 52), (true, 8, 64), (true, 12, 52), (true, 16, 40), (false, 8, 8), (false, 16, 12), (false, 20, 10), (false, 24, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t034 34 joint q u) = true := by decide +kernel
end Check034

end Erdos197Density.Rows.CompleteBatch

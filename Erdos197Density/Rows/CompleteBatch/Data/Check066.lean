module
public import Erdos197Density.Rows.CompleteBatch.Data.Table066
import all Erdos197Density.Rows.CompleteBatch.Data.Table066
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table065
import all Erdos197Density.Rows.CompleteBatch.Data.Table065
import Erdos197Density.Rows.CompleteBatch.Data.Check058

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check066
-- Binary input SHA-256 c9a88272e3ecab07d0b676a8b940fa37cb63066e3ff3bb86dc12cccbf861d2e7
nat_blobs "Check066.bin" [keep0 : 1202, m0_1 : 1202, m0_2 : 1202, m0_4 : 1202, m0_8 : 1202, m0_16 : 1202, m0_32 : 1202, m0_64 : 1202, m0_128 : 1202, m0_256 : 1202, m0_512 : 1202, m0_1024 : 1202, m0_2048 : 1202, m0_4096 : 1202, keep1 : 1202, m1_1 : 1202, m1_2 : 1202, m1_4 : 1202, m1_8 : 1202, m1_16 : 1202, m1_32 : 1202, m1_64 : 1202, m1_128 : 1202, m1_256 : 1202, m1_512 : 1202, m1_1024 : 1202, m1_2048 : 1202, m1_4096 : 1202]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 66, unpackEdges 55 0x412203224124072441260b2641280f28412a132a412c412e41304132413441364138413a413c413e41403f403d3e3b3c393a37383536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 33, unpackEdges 29 0x11201102132013061520150a172019201b201d201f201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040304030201020100⟩, ⟨1, 4, 17, unpackEdges 16 0x91009020b100d100f100f0e0d0c0b0a09080708070605040304030201020100⟩, ⟨1, 8, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨1, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩, ⟨4096, m0_4096⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 66, unpackEdges 55 0x412203224124072441260b2641280f28412a132a412c412e41304132413441364138413a413c413e41403f403d3e3b3c393a37383536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 33, unpackEdges 29 0x11201102132013061520150a172019201b201d201f201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040304030201020100⟩, ⟨1, 4, 17, unpackEdges 16 0x91009020b100d100f100f0e0d0c0b0a09080708070605040304030201020100⟩, ⟨1, 8, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨1, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩, ⟨4096, m1_4096⟩]⟩
public theorem link : Link 65 t065 t066 := ⟨4956, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 96), (true, 6, 176), (true, 16, 64), (true, 24, 52), (false, 16, 8), (false, 32, 12), (false, 40, 10)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t066 66 joint q u) = true := by decide +kernel
end Check066

end Erdos197Density.Rows.CompleteBatch

module
public import Erdos197Density.Rows.CompleteBatch.Data.Table052
import all Erdos197Density.Rows.CompleteBatch.Data.Table052
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table051
import all Erdos197Density.Rows.CompleteBatch.Data.Table051
import Erdos197Density.Rows.CompleteBatch.Data.Check044

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check052
-- Binary input SHA-256 a417b5c1b802b76c5972ee2845fd2060ef0570c79449d421828141bde3c8939c
nat_blobs "Check052.bin" [keep0 : 781, m0_1 : 781, m0_2 : 781, m0_4 : 781, m0_8 : 781, m0_16 : 781, m0_32 : 781, m0_64 : 781, m0_128 : 781, m0_256 : 781, m0_512 : 781, m0_1024 : 781, m0_2048 : 781, keep1 : 781, m1_1 : 781, m1_2 : 781, m1_4 : 781, m1_8 : 781, m1_16 : 781, m1_32 : 781, m1_64 : 781, m1_128 : 781, m1_256 : 781, m1_512 : 781, m1_1024 : 781, m1_2048 : 781]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 52, unpackEdges 44 0x331a011a331c051c331e091e33200d203322332433263328332a332c332e3330333231322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 26, unpackEdges 24 0x190e030e19100710191219141916191817181516131411120f100d0e0b0c090a09080708050605040304030201020100⟩, ⟨3, 4, 13, unpackEdges 13 0x70c0702090c0b0c0b0a09080706050605040304030201020100⟩, ⟨3, 8, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨3, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 52, unpackEdges 44 0x331a011a331c051c331e091e33200d203322332433263328332a332c332e3330333231322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 26, unpackEdges 24 0x190e030e19100710191219141916191817181516131411120f100d0e0b0c090a09080708050605040304030201020100⟩, ⟨3, 4, 13, unpackEdges 13 0x70c0702090c0b0c0b0a09080706050605040304030201020100⟩, ⟨3, 8, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨3, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩]⟩
public theorem link : Link 51 t051 t052 := ⟨3211, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 72), (true, 6, 128), (true, 8, 52), (true, 12, 80), (true, 24, 40), (false, 8, 12), (false, 16, 10), (false, 24, 12), (false, 32, 12), (false, 40, 8), (false, 48, 4)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t052 52 joint q u) = true := by decide +kernel
end Check052

end Erdos197Density.Rows.CompleteBatch

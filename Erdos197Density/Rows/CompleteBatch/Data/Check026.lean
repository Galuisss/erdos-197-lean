module
public import Erdos197Density.Rows.CompleteBatch.Data.Table026
import all Erdos197Density.Rows.CompleteBatch.Data.Table026
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table025
import all Erdos197Density.Rows.CompleteBatch.Data.Table025
import Erdos197Density.Rows.CompleteBatch.Data.Check018

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check026
-- Binary input SHA-256 b2be4ae45a417d259a2d2dda5074bd723a69dd1c3e60fd33b44644d56f2060f5
nat_blobs "Check026.bin" [keep0 : 155, m0_1 : 155, m0_2 : 155, m0_4 : 155, m0_8 : 155, m0_16 : 155, m0_32 : 155, m0_64 : 155, m0_128 : 155, m0_256 : 155, m0_512 : 155, keep1 : 155, m1_1 : 155, m1_2 : 155, m1_4 : 155, m1_8 : 155, m1_16 : 155, m1_32 : 155, m1_64 : 155, m1_128 : 155, m1_256 : 155, m1_512 : 155]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 26, unpackEdges 24 0x190e030e19100710191219141916191817181516131411120f100d0e0b0c090a09080708050605040304030201020100⟩, ⟨1, 2, 13, unpackEdges 13 0x70c0702090c0b0c0b0a09080706050605040304030201020100⟩, ⟨1, 4, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨1, 8, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 26, unpackEdges 24 0x190e030e19100710191219141916191817181516131411120f100d0e0b0c090a09080708050605040304030201020100⟩, ⟨1, 2, 13, unpackEdges 13 0x70c0702090c0b0c0b0a09080706050605040304030201020100⟩, ⟨1, 4, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨1, 8, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩]⟩
public theorem link : Link 25 t025 t026 := ⟨657, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 2, 72), (true, 3, 128), (true, 4, 52), (true, 6, 80), (true, 12, 40), (false, 4, 12), (false, 8, 10), (false, 12, 12), (false, 16, 12), (false, 20, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t026 26 joint q u) = true := by decide +kernel
end Check026

end Erdos197Density.Rows.CompleteBatch

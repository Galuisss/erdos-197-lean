module
public import Erdos197Density.Rows.CompleteBatch.Data.Table017
import all Erdos197Density.Rows.CompleteBatch.Data.Table017
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table016
import all Erdos197Density.Rows.CompleteBatch.Data.Table016
import Erdos197Density.Rows.CompleteBatch.Data.Check009

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check017
-- Binary input SHA-256 2bd8763a0cd06786faaea901f68f48bee2250bf12f3053909b78c5beb4e85df4
nat_blobs "Check017.bin" [keep0 : 48, m0_1 : 48, m0_2 : 48, m0_4 : 48, m0_8 : 48, m0_16 : 48, m0_32 : 48, m0_64 : 48, m0_128 : 48, keep1 : 48, m1_1 : 48, m1_2 : 48, m1_4 : 48, m1_8 : 48, m1_16 : 48, m1_32 : 48, m1_64 : 48, m1_128 : 48]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 17, unpackEdges 16 0x91009020b100d100f100f0e0d0c0b0a09080708070605040304030201020100⟩, ⟨0, 2, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨0, 4, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 17, unpackEdges 16 0x91009020b100d100f100f0e0d0c0b0a09080708070605040304030201020100⟩, ⟨0, 2, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨0, 4, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩]⟩
public theorem link : Link 16 t016 t017 := ⟨216, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 1, 96), (true, 2, 48), (true, 4, 52), (true, 8, 28), (false, 4, 8), (false, 8, 10), (false, 10, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t017 17 joint q u) = true := by decide +kernel
end Check017

end Erdos197Density.Rows.CompleteBatch

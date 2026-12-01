module
public import Erdos197Density.Rows.CompleteBatch.Data.Table025
import all Erdos197Density.Rows.CompleteBatch.Data.Table025
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table024
import all Erdos197Density.Rows.CompleteBatch.Data.Table024
import Erdos197Density.Rows.CompleteBatch.Data.Check017

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check025
-- Binary input SHA-256 3b6ecbb016aacd9f256997b219088c7c76bea79d060e8928d240f76452b6c217
nat_blobs "Check025.bin" [keep0 : 150, m0_1 : 150, m0_2 : 150, m0_4 : 150, m0_8 : 150, m0_16 : 150, m0_32 : 150, m0_64 : 150, m0_128 : 150, m0_256 : 150, m0_512 : 150, keep1 : 150, m1_1 : 150, m1_2 : 150, m1_4 : 150, m1_8 : 150, m1_16 : 150, m1_32 : 150, m1_64 : 150, m1_128 : 150, m1_256 : 150, m1_512 : 150]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 25, unpackEdges 23 0xd180d020f180f06111813181518171817161514131211100f0e0d0c0b0a09080708070605040304030201020100⟩, ⟨0, 2, 13, unpackEdges 13 0x70c0702090c0b0c0b0a09080706050605040304030201020100⟩, ⟨0, 4, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨0, 8, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 25, unpackEdges 23 0xd180d020f180f06111813181518171817161514131211100f0e0d0c0b0a09080708070605040304030201020100⟩, ⟨0, 2, 13, unpackEdges 13 0x70c0702090c0b0c0b0a09080706050605040304030201020100⟩, ⟨0, 4, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨0, 8, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩]⟩
public theorem link : Link 24 t024 t025 := ⟨620, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 2, 72), (true, 4, 52), (true, 6, 68), (true, 12, 32), (false, 4, 12), (false, 8, 10), (false, 12, 12), (false, 16, 10), (false, 20, 6)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t025 25 joint q u) = true := by decide +kernel
end Check025

end Erdos197Density.Rows.CompleteBatch

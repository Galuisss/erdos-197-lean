module
public import Erdos197Density.Rows.CompleteBatch.Data.Table049
import all Erdos197Density.Rows.CompleteBatch.Data.Table049
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table048
import all Erdos197Density.Rows.CompleteBatch.Data.Table048
import Erdos197Density.Rows.CompleteBatch.Data.Check041

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check049
-- Binary input SHA-256 17a11318de4b095b6c125c686867da5243b291901163ddafd6362a9445ceb5cc
nat_blobs "Check049.bin" [keep0 : 742, m0_1 : 742, m0_2 : 742, m0_4 : 742, m0_8 : 742, m0_16 : 742, m0_32 : 742, m0_64 : 742, m0_128 : 742, m0_256 : 742, m0_512 : 742, m0_1024 : 742, m0_2048 : 742, keep1 : 742, m1_1 : 742, m1_2 : 742, m1_4 : 742, m1_8 : 742, m1_16 : 742, m1_32 : 742, m1_64 : 742, m1_128 : 742, m1_256 : 742, m1_512 : 742, m1_1024 : 742, m1_2048 : 742]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 49, unpackEdges 41 0x193019021b301b061d301d0a1f301f0e213023302530273029302b302d302f302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 25, unpackEdges 23 0xd180d020f180f06111813181518171817161514131211100f0e0d0c0b0a09080708070605040304030201020100⟩, ⟨0, 4, 13, unpackEdges 13 0x70c0702090c0b0c0b0a09080706050605040304030201020100⟩, ⟨0, 8, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨0, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 49, unpackEdges 41 0x193019021b301b061d301d0a1f301f0e213023302530273029302b302d302f302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 25, unpackEdges 23 0xd180d020f180f06111813181518171817161514131211100f0e0d0c0b0a09080708070605040304030201020100⟩, ⟨0, 4, 13, unpackEdges 13 0x70c0702090c0b0c0b0a09080706050605040304030201020100⟩, ⟨0, 8, 7, unpackEdges 8 0x3060300050605040304030201020100⟩, ⟨0, 16, 4, unpackEdges 2 0x3020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩]⟩
public theorem link : Link 48 t048 t049 := ⟨3006, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 72), (true, 8, 52), (true, 12, 68), (true, 16, 60), (false, 8, 12), (false, 16, 10), (false, 24, 12), (false, 32, 10), (false, 40, 6)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t049 49 joint q u) = true := by decide +kernel
end Check049

end Erdos197Density.Rows.CompleteBatch

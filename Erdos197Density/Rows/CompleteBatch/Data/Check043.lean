module
public import Erdos197Density.Rows.CompleteBatch.Data.Table043
import all Erdos197Density.Rows.CompleteBatch.Data.Table043
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table042
import all Erdos197Density.Rows.CompleteBatch.Data.Table042
import Erdos197Density.Rows.CompleteBatch.Data.Check035

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check043
-- Binary input SHA-256 2ac4c687bf1f7e64ad9d7e567f2e53681af6a1fbf659b34ad8fe37841b5d5819
nat_blobs "Check043.bin" [keep0 : 501, m0_1 : 501, m0_2 : 501, m0_4 : 501, m0_8 : 501, m0_16 : 501, m0_32 : 501, m0_64 : 501, m0_128 : 501, m0_256 : 501, m0_512 : 501, m0_1024 : 501, keep1 : 501, m1_1 : 501, m1_2 : 501, m1_4 : 501, m1_8 : 501, m1_16 : 501, m1_32 : 501, m1_64 : 501, m1_128 : 501, m1_256 : 501, m1_512 : 501, m1_1024 : 501]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 43, unpackEdges 37 0x152a1500172a1704192a19081b2a1b0c1d2a1f2a212a232a252a272a292a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 22, unpackEdges 20 0x150c030c150e151015121514131411120f100d0e0b0c090a07080706050605040304030201020100⟩, ⟨2, 4, 11, unpackEdges 12 0x50a0500070a090a09080706050605040304030201020100⟩, ⟨2, 8, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 43, unpackEdges 37 0x152a1500172a1704192a19081b2a1b0c1d2a1f2a212a232a252a272a292a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 22, unpackEdges 20 0x150c030c150e151015121514131411120f100d0e0b0c090a07080706050605040304030201020100⟩, ⟨2, 4, 11, unpackEdges 12 0x50a0500070a090a09080706050605040304030201020100⟩, ⟨2, 8, 6, unpackEdges 4 0x504030201020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩]⟩
public theorem link : Link 42 t042 t043 := ⟨2138, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 60), (true, 12, 68), (true, 16, 60), (false, 8, 10), (false, 16, 10), (false, 32, 10), (false, 40, 4)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t043 43 joint q u) = true := by decide +kernel
end Check043

end Erdos197Density.Rows.CompleteBatch

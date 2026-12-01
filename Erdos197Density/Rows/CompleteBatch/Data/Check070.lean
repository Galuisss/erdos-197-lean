module
public import Erdos197Density.Rows.CompleteBatch.Data.Table070
import all Erdos197Density.Rows.CompleteBatch.Data.Table070
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table069
import all Erdos197Density.Rows.CompleteBatch.Data.Table069
import Erdos197Density.Rows.CompleteBatch.Data.Check062

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check070
-- Binary input SHA-256 c133bf2d476bb5097a28a65e47d418a27df300e1a903fd7c974f594b5479e14d
nat_blobs "Check070.bin" [keep0 : 1366, m0_1 : 1366, m0_2 : 1366, m0_4 : 1366, m0_8 : 1366, m0_16 : 1366, m0_32 : 1366, m0_64 : 1366, m0_128 : 1366, m0_256 : 1366, m0_512 : 1366, m0_1024 : 1366, m0_2048 : 1366, m0_4096 : 1366, keep1 : 1366, m1_1 : 1366, m1_2 : 1366, m1_4 : 1366, m1_8 : 1366, m1_16 : 1366, m1_32 : 1366, m1_64 : 1366, m1_128 : 1366, m1_256 : 1366, m1_512 : 1366, m1_1024 : 1366, m1_2048 : 1366, m1_4096 : 1366]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 70, unpackEdges 58 0x452403244526072645280b28452a0f2a452c132c452e45304532453445364538453a453c453e454045424544434441423f403d3e3b3c393a37383536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 35, unpackEdges 31 0x112211001322130415221508172219221b221d221f22212221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040304030201020100⟩, ⟨1, 4, 18, unpackEdges 17 0x110a030a110c110e11100f100d0e0b0c090a09080708050605040304030201020100⟩, ⟨5, 8, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨5, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩, ⟨4096, m0_4096⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 70, unpackEdges 58 0x452403244526072645280b28452a0f2a452c132c452e45304532453445364538453a453c453e454045424544434441423f403d3e3b3c393a37383536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304030201020100⟩, ⟨1, 2, 35, unpackEdges 31 0x112211001322130415221508172219221b221d221f22212221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040304030201020100⟩, ⟨1, 4, 18, unpackEdges 17 0x110a030a110c110e11100f100d0e0b0c090a09080708050605040304030201020100⟩, ⟨5, 8, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨5, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩, ⟨4096, m1_4096⟩]⟩
public theorem link : Link 69 t069 t070 := ⟨5648, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 100), (true, 6, 184), (true, 8, 52), (true, 24, 52), (false, 16, 8), (false, 32, 12), (false, 40, 10)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t070 70 joint q u) = true := by decide +kernel
end Check070

end Erdos197Density.Rows.CompleteBatch

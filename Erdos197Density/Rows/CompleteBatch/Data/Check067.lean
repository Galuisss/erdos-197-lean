module
public import Erdos197Density.Rows.CompleteBatch.Data.Table067
import all Erdos197Density.Rows.CompleteBatch.Data.Table067
meta import ShortCoverLiterals
public import Erdos197Density.Rows.CompleteBatch.Data.Table066
import all Erdos197Density.Rows.CompleteBatch.Data.Table066
import Erdos197Density.Rows.CompleteBatch.Data.Check059

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos197Density.Rows.CompleteBatch

namespace Check067
-- Binary input SHA-256 043979a18c8fc68ee69e8a333e68852b8890d9e4913a90086574790ba85c32c8
nat_blobs "Check067.bin" [keep0 : 1239, m0_1 : 1239, m0_2 : 1239, m0_4 : 1239, m0_8 : 1239, m0_16 : 1239, m0_32 : 1239, m0_64 : 1239, m0_128 : 1239, m0_256 : 1239, m0_512 : 1239, m0_1024 : 1239, m0_2048 : 1239, m0_4096 : 1239, keep1 : 1239, m1_1 : 1239, m1_2 : 1239, m1_4 : 1239, m1_8 : 1239, m1_16 : 1239, m1_32 : 1239, m1_64 : 1239, m1_128 : 1239, m1_256 : 1239, m1_512 : 1239, m1_1024 : 1239, m1_2048 : 1239, m1_4096 : 1239]
private noncomputable def half0 : Half := ⟨keep0, [⟨0, 1, 67, unpackEdges 57 0x2142210023422304254225082742270c294229102b422b142d422f42314233423542374239423b423d423f42414241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 34, unpackEdges 29 0x211203122114071421162118211a211c211e21201f201d1e1b1c191a17181516131411120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨2, 4, 17, unpackEdges 16 0x91009020b100d100f100f0e0d0c0b0a09080708070605040304030201020100⟩, ⟨2, 8, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨2, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m0_1⟩, ⟨2, m0_2⟩, ⟨4, m0_4⟩, ⟨8, m0_8⟩, ⟨16, m0_16⟩, ⟨32, m0_32⟩, ⟨64, m0_64⟩, ⟨128, m0_128⟩, ⟨256, m0_256⟩, ⟨512, m0_512⟩, ⟨1024, m0_1024⟩, ⟨2048, m0_2048⟩, ⟨4096, m0_4096⟩]⟩
private noncomputable def half1 : Half := ⟨keep1, [⟨0, 1, 67, unpackEdges 57 0x2142210023422304254225082742270c294229102b422b142d422f42314233423542374239423b423d423f42414241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201020100⟩, ⟨0, 2, 34, unpackEdges 29 0x211203122114071421162118211a211c211e21201f201d1e1b1c191a17181516131411120f100d0e0b0c090a0708050605040304030201020100⟩, ⟨2, 4, 17, unpackEdges 16 0x91009020b100d100f100f0e0d0c0b0a09080708070605040304030201020100⟩, ⟨2, 8, 9, unpackEdges 9 0x50805020708070605040304030201020100⟩, ⟨2, 16, 5, unpackEdges 3 0x30401020100⟩], [⟨1, m1_1⟩, ⟨2, m1_2⟩, ⟨4, m1_4⟩, ⟨8, m1_8⟩, ⟨16, m1_16⟩, ⟨32, m1_32⟩, ⟨64, m1_64⟩, ⟨128, m1_128⟩, ⟨256, m1_256⟩, ⟨512, m1_512⟩, ⟨1024, m1_1024⟩, ⟨2048, m1_2048⟩, ⟨4096, m1_4096⟩]⟩
public theorem link : Link 66 t066 t067 := ⟨5120, half0, half1, by decide +kernel⟩
@[expose] public def goals : List (Bool × Nat × Nat) := [(true, 4, 96), (true, 6, 176), (true, 16, 64), (true, 24, 52), (false, 16, 8), (false, 32, 12), (false, 40, 10), (false, 48, 8)]
public theorem scores : goals.all (fun (joint,q,u) => scoreOK t067 67 joint q u) = true := by decide +kernel
end Check067

end Erdos197Density.Rows.CompleteBatch

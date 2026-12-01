module
public meta import Lean.Elab.Command

public meta section
open Lean Elab Command

namespace Literal

private partial def fromBytes (b : ByteArray) (atPos n : Nat) : Nat := Id.run do
  if n ≤ 8 then
    let mut v := 0
    for j in [:n] do
      v := v ||| ((b[atPos+j]!).toNat <<< (8*j))
    return v
  let h := n/2
  return fromBytes b atPos h ||| (fromBytes b (atPos+h) (n-h) <<< (8*h))

private def declareLiteral (id : Name) (value : Nat) : CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ id
  liftCoreM <| addDecl <| .defnDecl {
    name, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit value,
    hints := .abbrev, safety := .safe
  }

private def readFile (file : Syntax) : CommandElabM ByteArray := do
  let dir := System.FilePath.mk (← getFileName) |>.parent.getD "."
  IO.FS.readBinFile (dir / file.isStrLit?.get!)

elab "nat_blob " id:ident file:str : command => do
  let bytes ← readFile file
  declareLiteral id.getId (fromBytes bytes 0 bytes.size)

/-- One binary file supplies the transparent literals of a whole certificate shard. -/
elab "nat_blobs " file:str "[" entries:(ident ":" num),* "]" : command => do
  let bytes ← readFile file
  let mut offset := 0
  for entry in entries.getElems do
    let size := entry.raw[2].isNatLit?.get!
    if offset+size > bytes.size then throwErrorAt file "truncated certificate data"
    declareLiteral entry.raw[0].getId (fromBytes bytes offset size)
    offset := offset+size
  if offset != bytes.size then throwErrorAt file "unused certificate data"

end Literal

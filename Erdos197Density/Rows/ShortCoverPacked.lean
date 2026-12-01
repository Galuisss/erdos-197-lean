import Erdos197Density.Rows.ShortCover

/-! Transparent packed witness getters. Positions use six bits for rows through length 63. -/

namespace Erdos197Density.Rows.ShortCover

private def pairAt (word offset : ℕ) : Comparison :=
  ((word >>> offset) &&& 63, (word >>> (offset+6)) &&& 63)

def unpackGeometry (size parentWidth : ℕ) (raw : ℕ → ℕ) : Geometry where
  size := size
  path i := let w := raw i
            ⟨pairAt w 63, pairAt w 75, w &&& 9223372036854775807⟩
  rule i := let w := raw i >>> 87
            let parent := w &&& (2^parentWidth-1)
            let r := w >>> parentWidth
            if parent = 0 then .root else
              .link (parent-1) ⟨r &&& 63, (r >>> 6) &&& 63, (r >>> 12) &&& 63,
                (r >>> 18) &&& 63, r.testBit 24⟩

private def unpackArc (width bits : ℕ) : Arc :=
  ⟨bits &&& (2^width-1), (bits >>> width) &&& (2^width-1), bits.testBit (2*width)⟩

private def unpackArcs (width : ℕ) : ℕ → ℕ → List Arc
  | 0, _ => []
  | len+1, bits => unpackArc width bits :: unpackArcs width len (bits >>> (2*width+1))

def unpackTable (size childWidth pathWidth : ℕ) (raw cycles : ℕ → ℕ) : Table where
  size := size
  cube i := let w := raw i
            ⟨w &&& 9223372036854775807, (w >>> 63) &&& 9223372036854775807⟩
  rule i := let op := raw i >>> 126
            if op = 0 then .score else if op.testBit 0 then
              let c := cycles (op >>> 1)
              let arcs := c >>> 6
              .cycle (unpackArc pathWidth arcs) (unpackArcs pathWidth (c &&& 63) (arcs >>> (2*pathWidth+1)))
            else
              .split ((op >>> 2) &&& 63) ((op >>> 8) &&& (2^childWidth-1)) (op >>> (8+childWidth))

end Erdos197Density.Rows.ShortCover

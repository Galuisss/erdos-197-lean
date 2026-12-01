import Erdos197Density.Rows.ShortFixed
import Erdos197Density.Rows.BitCount

/-! Partial prefix marks and upper bounds on every completion of a cube. -/

namespace Erdos197Density.Rows.ShortCover

open scoped BigOperators

structure Cube where
  yes : ℕ
  no : ℕ
  deriving DecidableEq

def Cube.Matches (c : Cube) (marks : ℕ → Bool) (color : Bool) : Prop :=
  (∀ i, c.yes.testBit i = true → marks i = color) ∧
  (∀ i, c.no.testBit i = true → marks i = !color)

def countBits (bits width : ℕ) : ℕ :=
  bitCountBlocks8 (bits % 2 ^ width) ((width + 7) / 8)

theorem countBits_eq (bits width : ℕ) : countBits bits width = bitCountSimple bits width := by
  unfold countBits
  rw [bitCountBlocks8_eq, bitCountSimple_mod_pad]
  omega

/-- A hole costs one unit against the unrestricted bound. A same-color present edge costs two. -/
def gapUpper (length gap holes : ℕ) (c : Cube) : ℕ :=
  let width := length - gap
  let missing := holes ||| (holes >>> gap)
  let same := (c.yes &&& (c.yes >>> gap)) ||| (c.no &&& (c.no >>> gap))
  2 * width - (countBits missing width + 2 * countBits (same ^^^ (same &&& missing)) width)

private theorem pair_charge (holes : ℕ) (marks : ℕ → Bool) (c : Cube) (color : Bool)
    (hm : c.Matches marks color) (i j : ℕ) :
    let hole := holes.testBit i || holes.testBit j
    let same := (c.yes.testBit i && c.yes.testBit j) || (c.no.testBit i && c.no.testBit j)
    pairScore (shortMaskRow holes marks i) (shortMaskRow holes marks j) +
      (if hole then 1 else 0) + 2 * (if same ^^ (same && hole) then 1 else 0) ≤ 2 := by
  dsimp only
  cases hi : holes.testBit i <;> cases hj : holes.testBit j <;>
    simp [shortMaskRow, pairScore, hi, hj]
  by_cases e : marks i = marks j
  · simp [e]; split <;> decide
  · have yy : (c.yes.testBit i && c.yes.testBit j) = false := by
      apply Bool.eq_false_of_not_eq_true
      intro h
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      exact e ((hm.1 i a).trans (hm.1 j b).symm)
    have nn : (c.no.testBit i && c.no.testBit j) = false := by
      apply Bool.eq_false_of_not_eq_true
      intro h
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      exact e ((hm.2 i a).trans (hm.2 j b).symm)
    simp [e]
    exact ⟨by simpa using yy, by simpa using nn⟩

theorem gapUpper_sound {marks : ℕ → Bool} {c : Cube} {color : Bool}
    (hm : c.Matches marks color) (n q holes : ℕ) :
    indexScore (shortMaskRow holes marks) n q ≤ gapUpper n q holes c := by
  let width := n-q
  let missing := holes ||| (holes >>> q)
  let same := (c.yes &&& (c.yes >>> q)) ||| (c.no &&& (c.no >>> q))
  have bound : indexScore (shortMaskRow holes marks) n q +
      bitCountSimple missing width + 2 * bitCountSimple (same ^^^ (same &&& missing)) width ≤ 2 * width := by
    unfold indexScore bitCountSimple
    change (∑ i ∈ Finset.range width, _) + _ + _ ≤ _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _i ∈ Finset.range width, 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [missing, same, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor,
          Nat.testBit_shiftRight, Nat.add_comm q i] using pair_charge holes marks c color hm i (i+q)
      _ = _ := by simp [Nat.mul_comm]
  simp only [gapUpper, countBits_eq]
  change _ ≤ 2 * width - (bitCountSimple missing width + 2 * bitCountSimple (same ^^^ (same &&& missing)) width)
  omega

def scoreUpper (kind : ScoreKind) (n q holes : ℕ) (c : Cube) : ℕ :=
  match kind with
  | .single => gapUpper n q holes c
  | .joint => 2 * gapUpper n q holes c + 4 * gapUpper n (2*q) holes c

theorem scoreUpper_sound {marks : ℕ → Bool} {c : Cube} {color : Bool}
    (hm : c.Matches marks color) (kind : ScoreKind) (n q holes : ℕ) :
    indexIntegerScore kind (shortMaskRow holes marks) n q ≤ scoreUpper kind n q holes c := by
  cases kind
  · exact gapUpper_sound hm n q holes
  · exact Nat.add_le_add (Nat.mul_le_mul_left 2 (gapUpper_sound hm n q holes))
      (Nat.mul_le_mul_left 4 (gapUpper_sound hm n (2*q) holes))

end Erdos197Density.Rows.ShortCover

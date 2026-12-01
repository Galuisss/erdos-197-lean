import Erdos197Density.Basic

/-! A kernel-checked byte table for finite disagreement counts. -/

namespace Erdos197Density.Rows

open scoped BigOperators

def bitCountSimple (word width : ℕ) : ℕ :=
  ∑ i ∈ Finset.range width, if word.testBit i then 1 else 0

private def byteCounts : ℕ := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

def byteCount (word : ℕ) : ℕ := (byteCounts >>> (4 * (word % 256))) % 16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem byteCount_checked : ∀ byte : Fin 256, byteCount byte.val = bitCountSimple byte.val 8 := by
  decide +kernel

theorem bitCountSimple_mod_pad (word width padded : ℕ) (hwidth : width ≤ padded) :
    bitCountSimple (word % 2 ^ width) padded = bitCountSimple word width := by
  unfold bitCountSimple
  rw [← Finset.sum_range_add_sum_Ico _ hwidth]
  have htail : (∑ i ∈ Finset.Ico width padded,
      if (word % 2 ^ width).testBit i then (1 : ℕ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [Nat.testBit_mod_two_pow, not_lt.mpr (Finset.mem_Ico.mp hi).1]
  rw [htail, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Nat.testBit_mod_two_pow, Finset.mem_range.mp hi]

theorem byteCount_eq (word : ℕ) : byteCount word = bitCountSimple word 8 := by
  have h := byteCount_checked ⟨word % 256, Nat.mod_lt _ (by omega)⟩
  change byteCount (word % 256) = bitCountSimple (word % 256) 8 at h
  calc
    byteCount word = byteCount (word % 256) := by simp [byteCount]
    _ = bitCountSimple (word % 256) 8 := h
    _ = bitCountSimple word 8 := bitCountSimple_mod_pad word 8 8 le_rfl

def bitCountBlocks8 (word : ℕ) : ℕ → ℕ
  | 0 => 0
  | count + 1 => byteCount word + bitCountBlocks8 (word >>> 8) count

theorem bitCountBlocks8_eq (word count : ℕ) :
    bitCountBlocks8 word count = bitCountSimple word (8 * count) := by
  induction count generalizing word with
  | zero => simp [bitCountBlocks8, bitCountSimple]
  | succ count ih =>
    simp only [bitCountBlocks8, ih, byteCount_eq, bitCountSimple]
    rw [show 8 * (count + 1) = 8 + 8 * count by omega, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [Nat.testBit_shiftRight]

def wordDisagreements (length gap word : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (length - gap), if word.testBit i = word.testBit (i + gap) then 0 else 1

theorem wordDisagreements_eq_bits (length gap word : ℕ) :
    wordDisagreements length gap word = bitCountSimple (word ^^^ (word >>> gap)) (length - gap) := by
  unfold wordDisagreements bitCountSimple
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm gap i]
  cases word.testBit i <;> cases word.testBit (i + gap) <;> rfl

def fastWordDisagreements (length gap word : ℕ) : ℕ :=
  bitCountBlocks8 ((word ^^^ (word >>> gap)) % 2 ^ (length - gap)) ((length - gap + 7) / 8)

theorem fastWordDisagreements_eq (length gap word : ℕ) :
    fastWordDisagreements length gap word = wordDisagreements length gap word := by
  have hwidth : length - gap ≤ 8 * ((length - gap + 7) / 8) := by
    have hd := Nat.div_add_mod (length - gap + 7) 8
    have hm := Nat.mod_lt (length - gap + 7) (by omega : 0 < 8)
    omega
  rw [fastWordDisagreements, bitCountBlocks8_eq,
    bitCountSimple_mod_pad _ _ _ hwidth, wordDisagreements_eq_bits]

end Erdos197Density.Rows

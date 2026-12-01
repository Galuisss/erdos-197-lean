import Erdos197Density.Rows.LayerCheck

/-! Bounded-size kernel checks assembled into complete row-table checks. -/

namespace Erdos197Density.Rows

def checkRange (length start count : ℕ) (predicate : ℕ → Bool) : Bool :=
  (List.range count).all (fun offset =>
    if start + offset < length then predicate (start + offset) else true)

theorem checkRange_sound {length start count index : ℕ} {predicate : ℕ → Bool}
    (h : checkRange length start count predicate = true)
    (hstart : start ≤ index) (hend : index < start + count) (hlength : index < length) :
    predicate index = true := by
  have hoffset : index - start < count := by omega
  have hi := List.all_eq_true.mp h (index - start) (List.mem_range.mpr hoffset)
  have he : start + (index - start) = index := by omega
  simpa only [he, ite_eq_left hlength] using hi

theorem rangeChecks_all {length step blocks : ℕ} {predicate : ℕ → Bool}
    (hstep : 0 < step) (hcover : length ≤ blocks * step)
    (hchecks : ∀ block, block < blocks → checkRange length (block * step) step predicate = true) :
    (List.range length).all predicate = true := by
  apply List.all_eq_true.mpr
  intro index hindex
  have hi : index < length := List.mem_range.mp hindex
  have hblock : index / step < blocks := (Nat.div_lt_iff_lt_mul hstep).mpr (hi.trans_le hcover)
  have hmod := Nat.mod_lt index hstep
  have hdecomp := Nat.div_add_mod index step
  rw [Nat.mul_comm step (index / step)] at hdecomp
  apply checkRange_sound (hchecks (index / step) hblock) (by omega) (by omega) hi

def checkSortedRange (table : WordTable) (start count : ℕ) : Bool :=
  checkRange (table.size - 1) start count
    (fun index => decide ((table.entry index).1 < (table.entry (index + 1)).1))

def checkExtensionsRange (previous evens odds output : LayerWitness) (start count : ℕ) : Bool :=
  checkRange (2 * previous.table.size) start count (extensionAt previous evens odds output)

def checkProvenanceRange (previous output : LayerWitness) (start count : ℕ) : Bool :=
  checkRange output.table.size start count (provenanceAt previous output)

theorem checkLayer_of_ranges {previous evens odds output : LayerWitness} {step sortedBlocks extensionBlocks provenanceBlocks : ℕ}
    (hstep : 0 < step)
    (hsortedCover : output.table.size - 1 ≤ sortedBlocks * step)
    (hextensionCover : 2 * previous.table.size ≤ extensionBlocks * step)
    (hprovenanceCover : output.table.size ≤ provenanceBlocks * step)
    (hsorted : ∀ block, block < sortedBlocks → checkSortedRange output.table (block * step) step = true)
    (hextensions : ∀ block, block < extensionBlocks →
      checkExtensionsRange previous evens odds output (block * step) step = true)
    (hprovenance : ∀ block, block < provenanceBlocks →
      checkProvenanceRange previous output (block * step) step = true) :
    checkLayer previous evens odds output = true := by
  have hs : sortedCheck output.table = true := rangeChecks_all hstep hsortedCover hsorted
  have he : checkExtensions previous evens odds output = true :=
    rangeChecks_all hstep hextensionCover hextensions
  have hp : checkProvenance previous output = true := rangeChecks_all hstep hprovenanceCover hprovenance
  simp only [checkLayer, hs, he, hp, Bool.true_and]

end Erdos197Density.Rows

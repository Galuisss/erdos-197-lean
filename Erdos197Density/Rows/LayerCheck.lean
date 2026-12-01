import Erdos197Density.Rows.TableCheck

/-! Executable checks for row-generation witnesses. -/

namespace Erdos197Density.Rows

def extensionAt (previous evens odds output : LayerWitness) (position : ℕ) : Bool :=
  match output.candidate position with
  | none => false
  | some witness => decide (ExtensionValid output.length previous.table evens.table odds.table output.table
      (position / 2) (decide (position % 2 = 1)) witness)

def provenanceAt (previous output : LayerWitness) (index : ℕ) : Bool :=
  match output.origin index with
  | none => false
  | some witness => decide (ProvenanceValid output.length previous.table output.table index witness)

def checkExtensions (previous evens odds output : LayerWitness) : Bool :=
  (List.range (2 * previous.table.size)).all (extensionAt previous evens odds output)

def checkProvenance (previous output : LayerWitness) : Bool :=
  (List.range output.table.size).all (provenanceAt previous output)

def checkLayer (previous evens odds output : LayerWitness) : Bool :=
  sortedCheck output.table && checkExtensions previous evens odds output && checkProvenance previous output

theorem checkProvenance_sound {previous output : LayerWitness}
    (h : checkProvenance previous output = true) :
    ∀ index, index < output.table.size →
      ∃ witness, ProvenanceValid output.length previous.table output.table index witness := by
  intro index hindex
  have hi := List.all_eq_true.mp h index (List.mem_range.mpr hindex)
  cases hwitness : output.origin index with
  | none => simp [provenanceAt, hwitness] at hi
  | some witness =>
    refine ⟨witness, ?_⟩
    simpa only [provenanceAt, hwitness, decide_eq_true_eq] using hi

theorem checkExtensions_sound {previous evens odds output : LayerWitness}
    (h : checkExtensions previous evens odds output = true) :
    ∀ highIndex, highIndex < previous.table.size → ∀ bit,
      ∃ witness, ExtensionValid output.length previous.table evens.table odds.table output.table
        highIndex bit witness := by
  intro highIndex hhigh bit
  let position := Nat.bit bit highIndex
  have hposition : position < 2 * previous.table.size := by
    change highIndex < previous.table.size at hhigh
    dsimp [position]
    cases bit <;> simp only [Nat.bit, Bool.cond_false, Bool.cond_true] <;> omega
  have hi := List.all_eq_true.mp h position (List.mem_range.mpr hposition)
  cases hwitness : output.candidate position with
  | none => simp [extensionAt, hwitness] at hi
  | some witness =>
    have hindex : position / 2 = highIndex := by
      dsimp [position]
      cases bit <;> simp only [Nat.bit, Bool.cond_false, Bool.cond_true] <;> omega
    have hbit : decide (position % 2 = 1) = bit := by
      dsimp [position]
      cases bit <;> simp [Nat.bit]
    refine ⟨witness, ?_⟩
    simpa only [extensionAt, hwitness, decide_eq_true_eq, hindex, hbit] using hi

theorem checkLayer_sound {n : ℕ} (hn : 1 ≤ n)
    {previous evens odds output : LayerWitness}
    (hlength : output.length = n + 2)
    (hprevious : TableComplete (n + 1) previous.table)
    (hevens : TableComplete ((n + 3) / 2) evens.table)
    (hodds : TableComplete ((n + 2) / 2) odds.table)
    (hsortedPrevious : TableSorted previous.table) (hsortedEvens : TableSorted evens.table)
    (hsortedOdds : TableSorted odds.table)
    (hcheck : checkLayer previous evens odds output = true) :
    TableSorted output.table ∧ TableComplete (n + 2) output.table := by
  simp only [checkLayer, Bool.and_eq_true] at hcheck
  refine ⟨sortedCheck_sound hcheck.1.1, ?_⟩
  apply tableComplete_of_witnesses hn hprevious hevens hodds
    hsortedPrevious hsortedEvens hsortedOdds
  · simpa only [hlength] using checkProvenance_sound hcheck.2
  · simpa only [hlength] using checkExtensions_sound hcheck.1.2

def checkSeed (layer : LayerWitness) : Bool :=
  decide (layer.table.size = 2 ^ layer.length) &&
    (List.range layer.table.size).all (fun index =>
      decide ((layer.table.entry index).1 = index ∧ (layer.table.entry index).2 = emptyFlags))

theorem checkSeed_sound {layer : LayerWitness} (h : checkSeed layer = true) :
    TableSorted layer.table ∧ TableComplete layer.length layer.table := by
  simp only [checkSeed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hentry : ∀ index, index < layer.table.size →
      (layer.table.entry index).1 = index ∧ (layer.table.entry index).2 = emptyFlags := by
    intro index hi
    exact h.2 index (List.mem_range.mpr hi)
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij hj
    rw [(hentry i (by change j < layer.table.size at hj; omega)).1, (hentry j hj).1]
    exact hij
  · intro word hw
    refine ⟨word, ?_, ?_⟩
    · simpa only [h.1] using hw.1
    · exact (hentry word (by rw [h.1]; exact hw.1)).1
  · intro index hi rank cut ha hp
    have he := (hentry index hi).2
    simp only [he, emptyFlags, OrientationFlags.Compatible]
    simp

end Erdos197Density.Rows

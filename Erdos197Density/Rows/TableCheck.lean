import Erdos197Density.Rows.Metadata

/-! Position witnesses for checking finite row-generation tables in chunks. -/

namespace Erdos197Density.Rows

structure WordTable where
  size : ℕ
  entry : ℕ → FlaggedWord

def TableSorted (table : WordTable) : Prop :=
  ∀ i j, i < j → j < table.size → (table.entry i).1 < (table.entry j).1

def sortedCheck (table : WordTable) : Bool :=
  (List.range (table.size - 1)).all (fun i => decide ((table.entry i).1 < (table.entry (i + 1)).1))

theorem sortedCheck_sound {table : WordTable} (h : sortedCheck table = true) : TableSorted table := by
  have hadj : ∀ i, i + 1 < table.size → (table.entry i).1 < (table.entry (i + 1)).1 := by
    intro i hi
    apply of_decide_eq_true
    exact List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  intro i j hij hj
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    have hlast := hadj (j - 1) (by omega)
    have hjEq : j - 1 + 1 = j := by omega
    rw [hjEq] at hlast
    by_cases hiEq : i = j - 1
    · simpa only [hiEq] using hlast
    · exact (ih (j - 1) (by omega) i (by omega) (by omega)).trans hlast

def Hit (table : WordTable) (word index : ℕ) : Prop :=
  index < table.size ∧ (table.entry index).1 = word

instance (table : WordTable) (word index : ℕ) : Decidable (Hit table word index) := by
  unfold Hit
  infer_instance

def Gap (table : WordTable) (word position : ℕ) : Prop :=
  position ≤ table.size ∧
    (0 < position → (table.entry (position - 1)).1 < word) ∧
    (position < table.size → word < (table.entry position).1)

instance (table : WordTable) (word position : ℕ) : Decidable (Gap table word position) := by
  unfold Gap
  infer_instance

theorem gap_excludes {table : WordTable} {word position : ℕ}
    (hsorted : TableSorted table) (hgap : Gap table word position) :
    ∀ index, index < table.size → (table.entry index).1 ≠ word := by
  intro index hindex
  by_cases hleft : index < position
  · have hposition : 0 < position := by omega
    have hle : (table.entry index).1 ≤ (table.entry (position - 1)).1 := by
      by_cases hiEq : index = position - 1
      · rw [hiEq]
      · exact (hsorted index (position - 1) (by omega) (by have := hgap.1; omega)).le
    exact ne_of_lt (hle.trans_lt (hgap.2.1 hposition))
  · have hposition : position < table.size := by omega
    have hle : (table.entry position).1 ≤ (table.entry index).1 := by
      by_cases hiEq : index = position
      · rw [hiEq]
      · exact (hsorted position index (by omega) hindex).le
    exact (ne_of_lt ((hgap.2.2 hposition).trans_le hle)).symm

def TableComplete (length : ℕ) (table : WordTable) : Prop :=
  (∀ word, RealizableWord length word → ∃ index, Hit table word index) ∧
    ∀ index, index < table.size → FlagsSound length (table.entry index)

inductive ExtensionWitness where
  | suffixMissing (position : ℕ)
  | parityConflict (lowIndex : ℕ)
  | evenMissing (position : ℕ)
  | oddMissing (position : ℕ)
  | kept (outputIndex : ℕ)
  deriving DecidableEq

structure Provenance where
  highIndex : ℕ
  lowIndex : ℕ
  deriving DecidableEq

def ProvenanceValid (length : ℕ) (previous output : WordTable)
    (index : ℕ) (witness : Provenance) : Prop :=
  Hit previous ((output.entry index).1 / 2) witness.highIndex ∧
    Hit previous ((output.entry index).1 % 2 ^ (length - 1)) witness.lowIndex ∧
    (output.entry index).2 = nextFlags (previous.entry witness.highIndex).2
      (previous.entry witness.lowIndex).2 length (output.entry index).1

instance (length : ℕ) (previous output : WordTable) (index : ℕ) (witness : Provenance) :
    Decidable (ProvenanceValid length previous output index witness) := by
  unfold ProvenanceValid
  infer_instance

theorem provenance_sound {n : ℕ} (hn : 1 ≤ n) {previous output : WordTable}
    (hsound : ∀ index, index < previous.size → FlagsSound (n + 1) (previous.entry index))
    {index : ℕ} {witness : Provenance}
    (h : ProvenanceValid (n + 2) previous output index witness) :
    FlagsSound (n + 2) (output.entry index) := by
  have hhigh := hsound witness.highIndex h.1.1
  have hlow := hsound witness.lowIndex h.2.1.1
  have hhigh' : FlagsSound (n + 1)
      ((output.entry index).1 / 2, (previous.entry witness.highIndex).2) := by
    simpa only [← h.1.2] using hhigh
  have hlow' : FlagsSound (n + 1)
      ((output.entry index).1 % 2 ^ (n + 1), (previous.entry witness.lowIndex).2) := by
    have hexp : n + 2 - 1 = n + 1 := by omega
    have hkey : (previous.entry witness.lowIndex).1 = (output.entry index).1 % 2 ^ (n + 1) := by
      simpa only [hexp] using h.2.1.2
    simpa only [← hkey] using hlow
  simpa only [← h.2.2] using nextFlags_sound hn hhigh' hlow'

def candidateWord (previous : WordTable) (highIndex : ℕ) (bit : Bool) : ℕ :=
  Nat.bit bit (previous.entry highIndex).1

def ExtensionValid (length : ℕ) (previous evens odds output : WordTable)
    (highIndex : ℕ) (bit : Bool) (witness : ExtensionWitness) : Prop :=
  let word := candidateWord previous highIndex bit
  match witness with
  | .suffixMissing position => Gap previous (word % 2 ^ (length - 1)) position
  | .parityConflict lowIndex =>
      Hit previous (word % 2 ^ (length - 1)) lowIndex ∧
        (nextFlags (previous.entry highIndex).2 (previous.entry lowIndex).2 length word).accepts = false
  | .evenMissing position => Gap evens (traceWord word 0 2 ((length + 1) / 2)) position
  | .oddMissing position => Gap odds (traceWord word 1 2 (length / 2)) position
  | .kept index => Hit output word index

instance (length : ℕ) (previous evens odds output : WordTable)
    (highIndex : ℕ) (bit : Bool) (witness : ExtensionWitness) :
    Decidable (ExtensionValid length previous evens odds output highIndex bit witness) := by
  unfold ExtensionValid
  cases witness <;> infer_instance

theorem extension_sound {n : ℕ} (hn : 1 ≤ n) {previous evens odds output : WordTable}
    (hprevious : TableComplete (n + 1) previous)
    (hevens : TableComplete ((n + 3) / 2) evens)
    (hodds : TableComplete ((n + 2) / 2) odds)
    (hsortedPrevious : TableSorted previous) (hsortedEvens : TableSorted evens)
    (hsortedOdds : TableSorted odds) {highIndex : ℕ} (hhigh : highIndex < previous.size)
    {bit : Bool} {witness : ExtensionWitness}
    (hvalid : ExtensionValid (n + 2) previous evens odds output highIndex bit witness)
    (hw : RealizableWord (n + 2) (candidateWord previous highIndex bit)) :
    ∃ index, Hit output (candidateWord previous highIndex bit) index := by
  let word := candidateWord previous highIndex bit
  have hhighKey : (previous.entry highIndex).1 = word / 2 := by
    dsimp [word, candidateWord]
    cases bit <;> simp only [Nat.bit, Bool.cond_false, Bool.cond_true] <;> omega
  cases witness with
  | suffixMissing position =>
    obtain ⟨index, hindex⟩ := hprevious.1 _ (hw.prefix (n + 1) (by omega))
    have hgap : Gap previous (word % 2 ^ (n + 1)) position := by
      simpa only [ExtensionValid, show n + 2 - 1 = n + 1 by omega] using hvalid
    exact False.elim (gap_excludes hsortedPrevious hgap index hindex.1 hindex.2)
  | parityConflict lowIndex =>
    have hlow : Hit previous (word % 2 ^ (n + 1)) lowIndex := by
      simpa only [ExtensionValid, show n + 2 - 1 = n + 1 by omega] using hvalid.1
    have hhighSound : FlagsSound (n + 1) (word / 2, (previous.entry highIndex).2) := by
      simpa only [← hhighKey] using hprevious.2 highIndex hhigh
    have hlowSound : FlagsSound (n + 1) (word % 2 ^ (n + 1), (previous.entry lowIndex).2) := by
      simpa only [← hlow.2] using hprevious.2 lowIndex hlow.1
    obtain ⟨_, rank, cut, ha, hp⟩ := hw
    have hcompat := nextFlags_sound hn hhighSound hlowSound rank cut ha hp
    have haccepts := OrientationFlags.accepts_of_compatible hcompat
    have hrejected := hvalid.2
    simp only [word] at haccepts
    rw [haccepts] at hrejected
    contradiction
  | evenMissing position =>
    obtain ⟨index, hindex⟩ := hevens.1 _
      (hw.trace 0 2 _ (by omega) (fun i hi => by omega))
    exact False.elim (gap_excludes hsortedEvens hvalid index hindex.1 hindex.2)
  | oddMissing position =>
    obtain ⟨index, hindex⟩ := hodds.1 _
      (hw.trace 1 2 _ (by omega) (fun i hi => by omega))
    exact False.elim (gap_excludes hsortedOdds hvalid index hindex.1 hindex.2)
  | kept index => exact ⟨index, hvalid⟩

structure LayerData where
  length : ℕ
  entries : Array FlaggedWord
  candidates : Array ExtensionWitness
  provenance : Array Provenance
  deriving DecidableEq

def LayerData.table (layer : LayerData) : WordTable :=
  ⟨layer.entries.size, fun index => (layer.entries[index]?).getD (0, emptyFlags)⟩

structure LayerWitness where
  length : ℕ
  table : WordTable
  candidate : ℕ → Option ExtensionWitness
  origin : ℕ → Option Provenance

def LayerData.witness (layer : LayerData) : LayerWitness :=
  ⟨layer.length, layer.table, fun index => layer.candidates[index]?, fun index => layer.provenance[index]?⟩

instance : Coe LayerData LayerWitness := ⟨LayerData.witness⟩

theorem tableComplete_of_witnesses {n : ℕ} (hn : 1 ≤ n)
    {previous evens odds output : WordTable}
    (hprevious : TableComplete (n + 1) previous)
    (hevens : TableComplete ((n + 3) / 2) evens)
    (hodds : TableComplete ((n + 2) / 2) odds)
    (hsortedPrevious : TableSorted previous) (hsortedEvens : TableSorted evens)
    (hsortedOdds : TableSorted odds)
    (hprovenance : ∀ index, index < output.size →
      ∃ witness, ProvenanceValid (n + 2) previous output index witness)
    (hextensions : ∀ highIndex, highIndex < previous.size → ∀ bit,
      ∃ witness, ExtensionValid (n + 2) previous evens odds output highIndex bit witness) :
    TableComplete (n + 2) output := by
  constructor
  · intro word hw
    obtain ⟨highIndex, hhigh⟩ := hprevious.1 _ hw.tail
    let bit := word.testBit 0
    have hword : candidateWord previous highIndex bit = word := by
      unfold candidateWord
      rw [hhigh.2]
      exact Nat.bit_bodd_div2 word
    obtain ⟨witness, hvalid⟩ := hextensions highIndex hhigh.1 bit
    simpa only [hword] using extension_sound hn hprevious hevens hodds
      hsortedPrevious hsortedEvens hsortedOdds hhigh.1 hvalid (by simpa only [hword] using hw)
  · intro index hindex
    obtain ⟨witness, hwitness⟩ := hprovenance index hindex
    exact provenance_sound hn hprevious.2 hwitness

end Erdos197Density.Rows

import Erdos197Density.Rows.Flags
import Std.Data.TreeMap.Lemmas

/-! Complete-row generation carrying cached parity requirements. -/

namespace Erdos197Density.Rows

abbrev FlaggedWord := ℕ × OrientationFlags

def emptyFlags : OrientationFlags := ⟨false, false⟩

def metadataSeed (length : ℕ) : List FlaggedWord :=
  (List.range (2 ^ length)).map (fun word => (word, emptyFlags))

def metadataStep (n : ℕ) (previous : List FlaggedWord) (evens odds : List ℕ) : List FlaggedWord :=
  let previousMap := Std.TreeMap.ofList previous
  let evenSet := Std.TreeSet.ofList evens
  let oddSet := Std.TreeSet.ofList odds
  previous.flatMap fun high =>
    [2 * high.1, 2 * high.1 + 1].filterMap fun word =>
      match previousMap[word % 2 ^ (n + 1)]? with
      | none => none
      | some lowFlags =>
          let flags := nextFlags high.2 lowFlags (n + 2) word
          if flags.accepts &&
              evenSet.contains (traceWord word 0 2 ((n + 3) / 2)) &&
              oddSet.contains (traceWord word 1 2 ((n + 2) / 2)) then
            some (word, flags)
          else none

def metadataNext : ℕ → List (List FlaggedWord) → List FlaggedWord
  | 0, _ => metadataSeed 1
  | 1, _ => metadataSeed 2
  | n + 2, previous =>
      metadataStep (n + 1) (previous.getD (n + 2) [])
        ((previous.getD ((n + 4) / 2) []).map Prod.fst)
        ((previous.getD ((n + 3) / 2) []).map Prod.fst)

def metadataTable : ℕ → List (List FlaggedWord)
  | 0 => [metadataSeed 0]
  | n + 1 =>
      let previous := metadataTable n
      previous ++ [metadataNext n previous]

def metadataWords (n : ℕ) : List ℕ := ((metadataTable n).getD n []).map Prod.fst

theorem metadataTable_length (n : ℕ) : (metadataTable n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [metadataTable, ih]

theorem treeMap_lookup_member {previous : List FlaggedWord} {word : ℕ} {flags : OrientationFlags}
    (h : (Std.TreeMap.ofList previous)[word]? = some flags) : (word, flags) ∈ previous := by
  rw [Std.TreeMap.ofList_eq_insertMany_empty, Std.TreeMap.getElem?_insertMany_list] at h
  simp only [Std.TreeMap.getElem?_emptyc, Option.or_none, List.findSomeRev?_eq_findSome?_reverse] at h
  obtain ⟨entry, hentry, he⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at he with heq
  · have hw : entry.1 = word := by simpa using heq
    have hf : entry.2 = flags := Option.some.inj he
    have hentry' : entry ∈ previous := List.mem_reverse.mp hentry
    simpa [← hw, ← hf] using hentry'

def FlagsSound (length : ℕ) (entry : FlaggedWord) : Prop :=
  ∀ rank cut, Admissible (Set.Iio length) rank →
    (∀ i, i < length → (entry.1.testBit i = true ↔ rank i < cut)) →
    entry.2.Compatible (decide (rank 0 < rank 1))

def MetadataComplete (length : ℕ) (entries : List FlaggedWord) : Prop :=
  (∀ word, RealizableWord length word → word ∈ entries.map Prod.fst) ∧
    ∀ entry ∈ entries, FlagsSound length entry

theorem treeMap_lookup_exists {previous : List FlaggedWord} {word : ℕ}
    (hw : word ∈ previous.map Prod.fst) :
    ∃ flags, (Std.TreeMap.ofList previous)[word]? = some flags := by
  have hc : (Std.TreeMap.ofList previous).contains word = true := by
    simpa [Std.TreeMap.contains_ofList, List.contains_iff_mem] using hw
  rw [Std.TreeMap.contains_eq_isSome_getElem?] at hc
  exact Option.isSome_iff_exists.mp hc

theorem nextFlags_sound {n word : ℕ} (hn : 1 ≤ n)
    {high lowFlags : OrientationFlags}
    (hhighSound : FlagsSound (n + 1) (word / 2, high))
    (hlowSound : FlagsSound (n + 1) (word % 2 ^ (n + 1), lowFlags)) :
    FlagsSound (n + 2) (word, nextFlags high lowFlags (n + 2) word) := by
  intro rank cut ha hp
  have hrestrict : Admissible (Set.Iio (n + 1)) rank :=
    ha.mono (fun i hi => by change i < n + 1 at hi; change i < n + 2; omega)
  have hlowPrefix : ∀ i, i < n + 1 →
      ((word % 2 ^ (n + 1)).testBit i = true ↔ rank i < cut) := by
    intro i hi
    simpa [Nat.testBit_mod_two_pow, hi] using hp i (by omega)
  have hlowFlags := hlowSound rank cut hrestrict hlowPrefix
  have hshift : Admissible (Set.Iio (n + 1)) (fun i => rank (i + 1)) := by
    have ht := (ha.affine 1 1 (by omega)).mono (T := Set.Iio (n + 1))
      (fun i hi => by change i < n + 1 at hi; change 1 + 1 * i < n + 2; omega)
    simpa [Nat.add_comm] using ht
  have hhighPrefix : ∀ i, i < n + 1 → ((word / 2).testBit i = true ↔ rank (i + 1) < cut) := by
    intro i hi
    rw [Nat.testBit_div_two]
    exact hp (i + 1) (by omega)
  have hhighFlags := hhighSound (fun i => rank (i + 1)) cut hshift hhighPrefix
  have halt := comparison_alternates ha (x := 0) (d := 1) (by omega)
    (by change 0 < n + 2; omega) (by change 0 + 1 < n + 2; omega)
    (by change 0 + 2 * 1 < n + 2; omega)
  norm_num at halt hhighFlags
  have hdir : decide (rank 1 < rank 2) = !decide (rank 0 < rank 1) := by
    by_cases h₀ : rank 0 < rank 1 <;> by_cases h₁ : rank 1 < rank 2 <;> simp_all; omega
  rw [hdir] at hhighFlags
  exact OrientationFlags.merge_compatible
    (OrientationFlags.merge_compatible (OrientationFlags.swap_compatible hhighFlags) hlowFlags)
    (endFlags_compatible ha hp)

theorem nextFlags_sound_of_previous {n word : ℕ} (hn : 1 ≤ n)
    {previous : List FlaggedWord} {high : FlaggedWord} {lowFlags : OrientationFlags}
    (hsound : ∀ entry ∈ previous, FlagsSound (n + 1) entry)
    (hhigh : high ∈ previous) (hword : high.1 = word / 2)
    (hlow : (Std.TreeMap.ofList previous)[word % 2 ^ (n + 1)]? = some lowFlags) :
    FlagsSound (n + 2) (word, nextFlags high.2 lowFlags (n + 2) word) := by
  apply nextFlags_sound hn
  · simpa only [← hword] using hsound high hhigh
  · exact hsound _ (treeMap_lookup_member hlow)

theorem metadataStep_sound {n : ℕ} (hn : 1 ≤ n)
    {previous : List FlaggedWord} {evens odds : List ℕ}
    (hsound : ∀ entry ∈ previous, FlagsSound (n + 1) entry) :
    ∀ entry ∈ metadataStep n previous evens odds, FlagsSound (n + 2) entry := by
  intro entry hentry
  simp only [metadataStep, List.mem_flatMap, List.mem_filterMap] at hentry
  obtain ⟨high, hhigh, word, hchild, he⟩ := hentry
  cases hlow : (Std.TreeMap.ofList previous)[word % 2 ^ (n + 1)]? with
  | none => simp [hlow] at he
  | some lowFlags =>
    simp only [hlow] at he
    split_ifs at he with hgate
    · have he' := Option.some.inj he
      subst entry
      apply nextFlags_sound_of_previous hn hsound hhigh ?_ hlow
      have hc : word = 2 * high.1 ∨ word = 2 * high.1 + 1 := by simpa using hchild
      omega

theorem metadataStep_complete {n : ℕ} (hn : 1 ≤ n)
    {previous : List FlaggedWord} {evens odds : List ℕ}
    (hprevious : MetadataComplete (n + 1) previous)
    (hevens : ∀ word, RealizableWord ((n + 3) / 2) word → word ∈ evens)
    (hodds : ∀ word, RealizableWord ((n + 2) / 2) word → word ∈ odds) :
    MetadataComplete (n + 2) (metadataStep n previous evens odds) := by
  refine ⟨?_, metadataStep_sound hn hprevious.2⟩
  intro word hw
  have hhighMember := hprevious.1 (word / 2) hw.tail
  obtain ⟨high, hhigh, hhighWord⟩ := List.mem_map.mp hhighMember
  have hlowMember := hprevious.1 _ (hw.prefix (n + 1) (by omega))
  obtain ⟨lowFlags, hlow⟩ := treeMap_lookup_exists hlowMember
  let flags := nextFlags high.2 lowFlags (n + 2) word
  have haccepts : flags.accepts = true := by
    obtain ⟨_, rank, cut, ha, hp⟩ := hw
    exact OrientationFlags.accepts_of_compatible
      (nextFlags_sound_of_previous hn hprevious.2 hhigh hhighWord hlow rank cut ha hp)
  have heven : traceWord word 0 2 ((n + 3) / 2) ∈ evens :=
    hevens _ (hw.trace 0 2 _ (by omega) (fun i hi => by omega))
  have hodd : traceWord word 1 2 ((n + 2) / 2) ∈ odds :=
    hodds _ (hw.trace 1 2 _ (by omega) (fun i hi => by omega))
  apply List.mem_map.mpr
  refine ⟨(word, flags), ?_, rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨high, hhigh, ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨word, ?_, ?_⟩
  · have hm := Nat.mod_lt word (by omega : 0 < 2)
    have he := Nat.mod_add_div word 2
    simp only [List.mem_cons]
    omega
  · simp only [hlow]
    have heven' : (Std.TreeSet.ofList evens).contains (traceWord word 0 2 ((n + 3) / 2)) = true := by
      simpa [Std.TreeSet.contains_ofList, List.contains_iff_mem] using heven
    have hodd' : (Std.TreeSet.ofList odds).contains (traceWord word 1 2 ((n + 2) / 2)) = true := by
      simpa [Std.TreeSet.contains_ofList, List.contains_iff_mem] using hodd
    have ha' : (nextFlags high.2 lowFlags (n + 2) word).accepts = true := haccepts
    simp only [ha', heven', hodd', Bool.true_and, ↓reduceIte]
    rfl

theorem metadataSeed_complete (length : ℕ) : MetadataComplete length (metadataSeed length) := by
  constructor
  · intro word hw
    simpa [metadataSeed, List.map_map, Function.comp_def] using hw.1
  · intro entry hentry
    obtain ⟨word, _, rfl⟩ := List.mem_map.mp hentry
    intro rank cut ha hp
    simp [OrientationFlags.Compatible, emptyFlags]

theorem metadataTable_complete (n : ℕ) :
    ∀ k, k ≤ n → MetadataComplete k ((metadataTable n).getD k []) := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst k
    exact metadataSeed_complete 0
  | succ n ih =>
    intro k hk
    rw [metadataTable]
    by_cases hold : k ≤ n
    · rw [List.getD_append _ _ _ _ (by rw [metadataTable_length]; omega)]
      exact ih k hold
    · have hkEq : k = n + 1 := by omega
      subst k
      rw [List.getD_append_right _ _ _ _ (by rw [metadataTable_length])]
      simp only [metadataTable_length, Nat.sub_self, List.getD_cons_zero]
      rcases n with _ | _ | n
      · exact metadataSeed_complete 1
      · exact metadataSeed_complete 2
      · apply metadataStep_complete (by omega) (ih (n + 2) le_rfl)
        · exact (ih ((n + 4) / 2) (by omega)).1
        · exact (ih ((n + 3) / 2) (by omega)).1

theorem RealizableWord.mem_metadata {length word : ℕ} (hw : RealizableWord length word) :
    word ∈ metadataWords length :=
  (metadataTable_complete length length le_rfl).1 word hw

end Erdos197Density.Rows

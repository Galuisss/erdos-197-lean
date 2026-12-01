import Erdos197Density.Rows.Complete
import Std.Data.TreeSet.Lemmas

/-! A complete-row generator whose retained words include every actual prefix. -/

namespace Erdos197Density.Rows

def traceWord (word start step : ℕ) : ℕ → ℕ
  | 0 => 0
  | length + 1 => Nat.bit (word.testBit start) (traceWord word (start + step) step length)

theorem traceWord_lt (word start step length : ℕ) : traceWord word start step length < 2 ^ length := by
  induction length generalizing start with
  | zero => simp [traceWord]
  | succ length ih =>
    have h := ih (start + step)
    simp only [traceWord, pow_succ]
    cases hb : word.testBit start <;> simp only [Nat.bit, Bool.cond_false, Bool.cond_true]
    all_goals omega

private theorem testBit_bit_zero (b : Bool) (word : ℕ) : (Nat.bit b word).testBit 0 = b := by
  cases b <;> simp [Nat.bit, Nat.testBit_zero]

theorem traceWord_testBit (word start step length i : ℕ) (hi : i < length) :
    (traceWord word start step length).testBit i = word.testBit (start + step * i) := by
  induction length generalizing start i with
  | zero => omega
  | succ length ih =>
    cases i with
    | zero => simp [traceWord]
    | succ i =>
      simp only [traceWord, Nat.testBit_bit_succ]
      rw [ih (start + step) i (by omega)]
      congr 1
      ring

theorem traceWord_prepend_succ (b : Bool) (word start step length : ℕ) :
    traceWord (Nat.bit b word) (start + 1) step length = traceWord word start step length := by
  induction length generalizing start with
  | zero => rfl
  | succ length ih =>
    simp only [traceWord, Nat.testBit_bit_succ]
    rw [show start + 1 + step = (start + step) + 1 by omega, ih]

theorem traceWord_prepend_even (b : Bool) (word length : ℕ) :
    traceWord (Nat.bit b word) 0 2 (length + 1) = Nat.bit b (traceWord word 1 2 length) := by
  simp only [traceWord, testBit_bit_zero, zero_add]
  rw [show (2 : ℕ) = 1 + 1 by omega, traceWord_prepend_succ]

theorem traceWord_prepend_odd (b : Bool) (word length : ℕ) :
    traceWord (Nat.bit b word) 1 2 length = traceWord word 0 2 length :=
  traceWord_prepend_succ b word 0 2 length

def RealizableWord (length word : ℕ) : Prop :=
  word < 2 ^ length ∧ ∃ rank cut, Admissible (Set.Iio length) rank ∧
    ∀ i, i < length → (word.testBit i = true ↔ rank i < cut)

theorem RealizableWord.prefix {length word : ℕ} (hw : RealizableWord length word)
    (k : ℕ) (hk : k ≤ length) : RealizableWord k (word % 2 ^ k) := by
  obtain ⟨hbound, rank, cut, ha, hp⟩ := hw
  refine ⟨Nat.mod_lt _ (by positivity), rank, cut, ha.mono ?_, ?_⟩
  · intro i hi
    exact lt_of_lt_of_le hi hk
  · intro i hi
    simpa [Nat.testBit_mod_two_pow, hi] using hp i (hi.trans_le hk)

theorem RealizableWord.tail {length word : ℕ} (hw : RealizableWord (length + 1) word) :
    RealizableWord length (word / 2) := by
  obtain ⟨hbound, rank, cut, ha, hp⟩ := hw
  refine ⟨?_, fun i => rank (1 + i), cut, ?_, ?_⟩
  · rw [pow_succ] at hbound
    omega
  · have ht := (ha.affine 1 1 (by omega)).mono (T := Set.Iio length)
      (fun i hi => by change i < length at hi; change 1 + 1 * i < length + 1; simp only [one_mul]; omega)
    simpa only [one_mul] using ht
  · intro i hi
    simpa [Nat.testBit_div_two, Nat.add_comm] using hp (i + 1) (by omega)

theorem RealizableWord.trace {length word : ℕ} (hw : RealizableWord length word)
    (start step size : ℕ) (hstep : 0 < step)
    (hindices : ∀ i, i < size → start + step * i < length) :
    RealizableWord size (traceWord word start step size) := by
  obtain ⟨hbound, rank, cut, ha, hp⟩ := hw
  refine ⟨traceWord_lt word start step size, fun i => rank (start + step * i), cut, ?_, ?_⟩
  · exact (ha.affine start step hstep).mono (fun i hi => hindices i hi)
  · intro i hi
    rw [traceWord_testBit word start step size i hi]
    exact hp _ (hindices i hi)

def wordScreen (length word : ℕ) : Bool :=
  decide (CompleteParityScreen (fun i : Fin length => word.testBit i.val))

theorem RealizableWord.screen {length word : ℕ} (hw : RealizableWord length word) :
    wordScreen length word = true := by
  obtain ⟨_, rank, cut, ha, hp⟩ := hw
  exact decide_eq_true (completeParityScreen_of_prefix ha cut (fun i => hp i.val i.isLt))

def extendWords (n : ℕ) (previous evens odds : List ℕ) : List ℕ :=
  let previousSet := Std.TreeSet.ofList previous
  let evenSet := Std.TreeSet.ofList evens
  let oddSet := Std.TreeSet.ofList odds
  (previous.flatMap (fun word => [2 * word, 2 * word + 1])).filter (fun word =>
    previousSet.contains (word % 2 ^ (n + 1)) &&
    evenSet.contains (traceWord word 0 2 ((n + 3) / 2)) &&
    oddSet.contains (traceWord word 1 2 ((n + 2) / 2)) && wordScreen (n + 2) word)

def retainedWords : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | n + 2 => extendWords n (retainedWords (n + 1))
      (retainedWords ((n + 3) / 2)) (retainedWords ((n + 2) / 2))
termination_by n => n
decreasing_by all_goals omega

/-- Every genuine complete-row prefix survives the recursive generator. -/
theorem RealizableWord.mem_retained {length word : ℕ} (hw : RealizableWord length word) :
    word ∈ retainedWords length := by
  induction length using Nat.strong_induction_on generalizing word with
  | h length ih =>
    rcases length with _ | length
    · have he : word = 0 := by have := hw.1; norm_num at this; omega
      simp [he, retainedWords]
    · rcases length with _ | n
      · have he : word = 0 ∨ word = 1 := by have := hw.1; norm_num at this; omega
        rcases he with rfl | rfl <;> simp [retainedWords]
      · have htail : word / 2 ∈ retainedWords (n + 1) := ih _ (by omega) hw.tail
        have hprefix : word % 2 ^ (n + 1) ∈ retainedWords (n + 1) :=
          ih _ (by omega) (hw.prefix (n + 1) (by omega))
        have heven : traceWord word 0 2 ((n + 3) / 2) ∈ retainedWords ((n + 3) / 2) := by
          apply ih _ (by omega)
          exact hw.trace 0 2 _ (by omega) (fun i hi => by omega)
        have hodd : traceWord word 1 2 ((n + 2) / 2) ∈ retainedWords ((n + 2) / 2) := by
          apply ih _ (by omega)
          exact hw.trace 1 2 _ (by omega) (fun i hi => by omega)
        rw [retainedWords, extendWords, List.mem_filter]
        refine ⟨?_, ?_⟩
        · apply List.mem_flatMap.mpr
          refine ⟨word / 2, htail, ?_⟩
          have hm := Nat.mod_lt word (by omega : 0 < 2)
          have he := Nat.mod_add_div word 2
          simp only [List.mem_cons]
          omega
        · simp only [Bool.and_eq_true, Std.TreeSet.contains_ofList, List.contains_iff_mem]
          exact ⟨⟨⟨hprefix, heven⟩, hodd⟩, hw.screen⟩

def encodeWord : {length : ℕ} → (Fin length → Bool) → ℕ
  | 0, _ => 0
  | length + 1, w => Nat.bit (w 0) (encodeWord (fun i : Fin length => w i.succ))

theorem encodeWord_lt {length : ℕ} (w : Fin length → Bool) : encodeWord w < 2 ^ length := by
  induction length with
  | zero => simp [encodeWord]
  | succ length ih =>
    have ht := ih (fun i : Fin length => w i.succ)
    simp only [encodeWord, pow_succ]
    cases hbit : w 0 <;> simp only [Nat.bit, Bool.cond_false, Bool.cond_true]
    all_goals omega

theorem encodeWord_testBit {length : ℕ} (w : Fin length → Bool) (i : ℕ) (hi : i < length) :
    (encodeWord w).testBit i = w ⟨i, hi⟩ := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    cases i with
    | zero => simp [encodeWord]
    | succ i =>
      simp only [encodeWord, Nat.testBit_bit_succ]
      exact ih (fun j : Fin length => w j.succ) i (by omega)

theorem encodeWord_realizable {length : ℕ} {w : Fin length → Bool} {rank : ℕ → ℕ}
    (ha : Admissible (Set.Iio length) rank) (cut : ℕ)
    (hp : ∀ i : Fin length, w i = true ↔ rank i.val < cut) :
    RealizableWord length (encodeWord w) := by
  refine ⟨encodeWord_lt w, rank, cut, ha, ?_⟩
  intro i hi
  rw [encodeWord_testBit w i hi]
  exact hp ⟨i, hi⟩

theorem actual_completeWord_mem {S : Set ℕ} {rank : ℕ → ℕ}
    (ha : Admissible S rank) (cut base step length : ℕ) (hstep : 0 < step)
    (hfull : ∀ i : Fin length, base + step * i.val ∈ S) :
    encodeWord (fun i : Fin length => decide (rank (base + step * i.val) < cut)) ∈
      retainedWords length := by
  have hrank : Admissible (Set.Iio length) (fun i => rank (base + step * i)) :=
    (ha.affine base step hstep).mono (fun i hi => hfull ⟨i, hi⟩)
  exact (encodeWord_realizable hrank cut (by intro i; simp)).mem_retained

end Erdos197Density.Rows

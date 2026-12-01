import Erdos197Density.Rows.ShortBinary

/-! Boolean circuits with the semantics of genuine short-row bounds. -/

namespace Erdos197Density.Rows

open scoped BigOperators

def shortAllRange : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, start, n, p => if start < n then p start else true
  | depth + 1, start, n, p =>
    if start < n then shortAllRange depth start n p &&
      shortAllRange depth (start + 2 ^ depth) n p else true

theorem shortAllRange_spec (depth start n : ℕ) (p : ℕ → Bool) :
    shortAllRange depth start n p = true ↔
      ∀ i, start ≤ i → i < start + 2 ^ depth → i < n → p i = true := by
  induction depth generalizing start with
  | zero =>
    by_cases hs : start < n
    · simp only [shortAllRange, hs, ↓reduceIte]
      constructor
      · intro h i hstart hend _
        have he : i = start := by norm_num at hend; omega
        simpa only [he] using h
      · intro h
        exact h start (by omega) (by norm_num) hs
    · simp only [shortAllRange, hs, ↓reduceIte, true_iff]
      intro i hstart _ hin
      omega
  | succ depth ih =>
    by_cases hs : start < n
    · rw [shortAllRange, ite_eq_left hs, Bool.and_eq_true, ih, ih]
      constructor
      · rintro ⟨hl, hr⟩ i hstart hend hin
        by_cases hmid : i < start + 2 ^ depth
        · exact hl i hstart hmid hin
        · apply hr i (by omega) ?_ hin
          rw [pow_succ] at hend
          omega
      · intro h
        constructor
        · intro i hstart hend hin
          apply h i hstart ?_ hin
          rw [pow_succ]
          omega
        · intro i hstart hend hin
          apply h i (by omega) ?_ hin
          rw [pow_succ]
          omega
    · simp only [shortAllRange, hs, ↓reduceIte, true_iff]
      intro i hstart _ hin
      omega

def shortAll (n : ℕ) (p : ℕ → Bool) : Bool := shortAllRange 6 0 n p

theorem shortAll_spec (n : ℕ) (p : ℕ → Bool) (hn : n ≤ 64) :
    shortAll n p = true ↔ ∀ i, i < n → p i = true := by
  rw [shortAll, shortAllRange_spec]
  constructor
  · intro h i hi
    exact h i (by omega) (by norm_num; omega) hi
  · intro h i _ _ hi
    exact h i hi

def shortRawScreen (n : ℕ) (holes marks : ℕ → Bool) (comparisons : ℕ → ℕ → Bool) : Bool :=
  shortAll n (fun y => shortAll y (fun x =>
    (holes x || holes y || !marks x || marks y || comparisons x y) &&
    (holes x || holes y || marks x || !marks y || !comparisons x y))) &&
  shortAll n (fun y => shortAll (min y (n - 1 - y)) (fun d =>
    let x := y - (d + 1)
    let z := y + (d + 1)
    (holes x || holes y || holes z || comparisons x y || comparisons y z) &&
    (holes x || holes y || holes z || !comparisons x y || !comparisons y z))) &&
  shortAll n (fun z => shortAll z (fun y => shortAll y (fun x =>
    (!comparisons x y || !comparisons y z || comparisons x z) &&
    (comparisons x y || comparisons y z || !comparisons x z))))

def shortWidth (n : ℕ) : ℕ :=
  if n < 2 then 1 else if n < 4 then 2 else if n < 8 then 3 else if n < 16 then 4 else
  if n < 32 then 5 else if n < 64 then 6 else if n < 128 then 7 else
  if n < 256 then 8 else if n < 512 then 9 else 10

def shortScoreCap (kind : ScoreKind) (n : ℕ) : ℕ :=
  match kind with
  | .single => 2 * n
  | .joint => 12 * n

def shortScoreWidth (kind : ScoreKind) (n : ℕ) : ℕ := max 4 (shortWidth (shortScoreCap kind n))

theorem shortWidth_pos (n : ℕ) : 0 < shortWidth n := by
  unfold shortWidth
  split_ifs <;> omega

theorem shortWidth_bound (n : ℕ) (hn : n < 1024) : n < 2 ^ shortWidth n := by
  unfold shortWidth
  split_ifs <;> norm_num <;> omega

theorem shortScoreWidth_ge (kind : ScoreKind) (n : ℕ) : 4 ≤ shortScoreWidth kind n := Nat.le_max_left _ _

def shortPairBits (width shift : ℕ) (holes marks : ℕ → Bool) (i j : ℕ) : List Bool :=
  let incident := holes i || holes j
  let discord := !incident && (marks i ^^ marks j)
  List.replicate shift false ++ [incident, discord] ++ List.replicate (width - shift - 2) false

def shortScoreTerms (kind : ScoreKind) (n q : ℕ) (holes marks : ℕ → Bool) : List (List Bool) :=
  match kind with
  | .single => (List.range (n - q)).map (fun i => shortPairBits (shortScoreWidth kind n) 0 holes marks i (i + q))
  | .joint => (List.range (n - q)).map (fun i => shortPairBits (shortScoreWidth kind n) 1 holes marks i (i + q)) ++
      (List.range (n - 2 * q)).map (fun i => shortPairBits (shortScoreWidth kind n) 2 holes marks i (i + 2 * q))

def shortScoreBits (kind : ScoreKind) (n q : ℕ) (holes marks : ℕ → Bool) : List Bool :=
  shortBinarySum (shortScoreWidth kind n) (shortScoreTerms kind n q holes marks)

def shortHoleTerms (n : ℕ) (holes : ℕ → Bool) : List (List Bool) :=
  (List.range n).map (fun i => holes i :: List.replicate (shortWidth n - 1) false)

def shortHoleBits (n : ℕ) (holes : ℕ → Bool) : List Bool := shortBinarySum (shortWidth n) (shortHoleTerms n holes)

def shortBooleanBound (kind : ScoreKind) (n h q upper : ℕ) : Prop :=
  ∀ holes marks : ℕ → Bool, ∀ comparisons : ℕ → ℕ → Bool,
    (shortCmp (shortHoleBits n holes) (shortNumber (shortWidth n) h)).2 = true →
    shortRawScreen n holes marks comparisons = true →
    shortLe (shortScoreBits kind n q holes marks) (shortNumber (shortScoreWidth kind n) upper) = true

theorem shortPairBits_length (width shift : ℕ) (holes marks : ℕ → Bool) (i j : ℕ) (hs : shift + 2 ≤ width) :
    (shortPairBits width shift holes marks i j).length = width := by
  simp only [shortPairBits, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

theorem shortPairBits_encode (width shift : ℕ) (w : ℕ → Option Bool) (i j : ℕ) :
    shortValue (shortPairBits width shift (fun k => (w k).isNone) (fun k => (w k).getD false) i j) =
      2 ^ shift * pairScore (w i) (w j) := by
  rcases hwi : w i with _ | (_ | _) <;> rcases hwj : w j with _ | (_ | _) <;>
    simp [shortPairBits, shortValue_append, shortValue_replicate_false, shortValue, hwi, hwj, pairScore]

private theorem short_range_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]

theorem shortScoreBits_spec (kind : ScoreKind) (n q : ℕ) (holes marks : ℕ → Bool) :
    (shortScoreBits kind n q holes marks).length = shortScoreWidth kind n ∧
    shortValue (shortScoreBits kind n q holes marks) =
      ((shortScoreTerms kind n q holes marks).map shortValue).sum % 2 ^ shortScoreWidth kind n := by
  apply shortBinarySum_spec
  intro bs hbs
  have hw := shortScoreWidth_ge kind n
  cases kind <;> simp only [shortScoreTerms, List.mem_map, List.mem_append] at hbs
  · obtain ⟨i, _, rfl⟩ := hbs
    exact shortPairBits_length _ _ _ _ _ _ (by omega)
  · rcases hbs with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;>
      exact shortPairBits_length _ _ _ _ _ _ (by omega)

theorem shortScoreBits_encode (kind : ScoreKind) (n q : ℕ) (w : ℕ → Option Bool) :
    shortValue (shortScoreBits kind n q (fun i => (w i).isNone) (fun i => (w i).getD false)) =
      indexIntegerScore kind w n q % 2 ^ shortScoreWidth kind n := by
  rw [(shortScoreBits_spec _ _ _ _ _).2]
  congr 1
  have hp (width shift : ℕ) : ∀ i j, shortValue (shortPairBits width shift (fun k => (w k).isNone)
      (fun k => (w k).getD false) i j) = 2 ^ shift * pairScore (w i) (w j) :=
    shortPairBits_encode width shift w
  cases kind <;> simp only [shortScoreTerms, List.map_map, Function.comp_def,
    List.map_append, List.sum_append, hp, short_range_sum,
    indexIntegerScore, indexScore, indexJointScore]
  · simp
  · simp only [show 2 ^ 1 = 2 by decide, show 2 ^ 2 = 4 by decide]
    rw [← Finset.mul_sum, ← Finset.mul_sum]

theorem shortHoleBits_spec (n : ℕ) (holes : ℕ → Bool) : (shortHoleBits n holes).length = shortWidth n := by
  apply (shortBinarySum_spec _ _ ?_).1
  intro bs hbs
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hbs
  have := shortWidth_pos n
  simp
  omega

theorem shortHoleBits_encode (n : ℕ) (w : ℕ → Option Bool) :
    shortValue (shortHoleBits n (fun i => (w i).isNone)) = indexHoleCount w n % 2 ^ shortWidth n := by
  unfold shortHoleBits
  rw [(shortBinarySum_spec _ _ (by
    intro bs hbs
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hbs
    have := shortWidth_pos n
    simp
    omega)).2]
  congr 1
  simp only [shortHoleTerms, List.map_map, Function.comp_def, short_range_sum, indexHoleCount]
  apply Finset.sum_congr rfl
  intro i _
  cases hwi : w i <;> simp [shortValue, shortValue_replicate_false]

theorem shortRawScreen_of_prefix {n : ℕ} {w : ℕ → Option Bool}
    {rank : ℕ → ℕ} {cut : ℕ}
    (hn : n ≤ 63) (ha : Admissible (present (fun i : Fin n => w i.val)) rank)
    (hp : IsPrefix (fun i : Fin n => w i.val) rank cut) :
    shortRawScreen n (fun i => (w i).isNone) (fun i => (w i).getD false)
      (fun x y => decide (rank x < rank y)) = true := by
  have member (i : ℕ) (hi : i < n) (b : Bool) (hb : w i = some b) :
      i ∈ present (fun i : Fin n => w i.val) := ⟨hi, by simp [hb]⟩
  have hprefix (i : ℕ) (hi : i < n) (b : Bool) (hb : w i = some b) :
      b = true ↔ rank i < cut := hp ⟨i, hi⟩ b hb
  simp only [shortRawScreen, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply (shortAll_spec _ _ (by omega)).mpr
    intro y hy
    apply (shortAll_spec _ _ (by omega)).mpr
    intro x hx
    have hx' : x < n := hx.trans hy
    cases hwx : w x with
    | none => simp
    | some bx =>
      cases hwy : w y with
      | none => simp
      | some byy =>
        have hpx := hprefix x hx' bx hwx
        have hpy := hprefix y hy byy hwy
        cases bx <;> cases byy <;> simp only [Bool.false_eq_true, false_iff, true_iff] at hpx hpy <;>
          simp <;> omega
  · apply (shortAll_spec _ _ (by omega)).mpr
    intro y hy
    apply (shortAll_spec _ _ (by omega)).mpr
    intro d hd
    have hx : y - (d + 1) < n := by omega
    have hz : y + (d + 1) < n := by omega
    cases hwx : w (y - (d + 1)) with
    | none => simp
    | some bx =>
      cases hwy : w y with
      | none => simp
      | some byy =>
        cases hwz : w (y + (d + 1)) with
        | none => simp
        | some bz =>
          have hm := ha.mid _ _ _ (member _ hx bx hwx) (member _ hy byy hwy)
            (member _ hz bz hwz) (by omega) (by omega)
          have hne : rank (y - (d + 1)) ≠ rank y := by
            intro he
            have := ha.inj (member _ hx bx hwx) (member _ hy byy hwy) he
            omega
          by_cases h₁ : rank (y - (d + 1)) < rank y <;>
            by_cases h₂ : rank y < rank (y + (d + 1)) <;> simp_all <;> omega
  · apply (shortAll_spec _ _ (by omega)).mpr
    intro z hz
    apply (shortAll_spec _ _ (by omega)).mpr
    intro y hy
    apply (shortAll_spec _ _ (by omega)).mpr
    intro x hx
    by_cases h₁ : rank x < rank y <;> by_cases h₂ : rank y < rank z <;>
      by_cases h₃ : rank x < rank z <;> simp_all <;> omega

theorem shortScoreBits_bound {kind : ScoreKind} {n q upper : ℕ} {w : ℕ → Option Bool}
    (hn : n ≤ 63)
    (hb : shortLe (shortScoreBits kind n q (fun i => (w i).isNone) (fun i => (w i).getD false))
      (shortNumber (shortScoreWidth kind n) upper) = true) :
    indexIntegerScore kind w n q ≤ upper := by
  have hnat := (shortLe_spec _ _ (by rw [(shortScoreBits_spec _ _ _ _ _).1, shortNumber_length])).mp hb
  rw [shortScoreBits_encode, shortNumber_value] at hnat
  have hsingle (gap : ℕ) : indexScore w n gap ≤ 2 * (n - gap) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (n - gap), (2 : ℕ) :=
        Finset.sum_le_sum (fun _ _ => pairScore_le_two _ _)
      _ = _ := by simp [Nat.mul_comm]
  have hscore : indexIntegerScore kind w n q < 2 ^ shortScoreWidth kind n := by
    have h₁ := hsingle q
    have h₂ := hsingle (2 * q)
    have hcap : indexIntegerScore kind w n q ≤ shortScoreCap kind n := by
      cases kind <;> simp only [indexIntegerScore, indexJointScore, shortScoreCap] <;> omega
    have hlt := shortWidth_bound (shortScoreCap kind n) (by
      cases kind <;> simp only [shortScoreCap] <;> omega)
    apply hcap.trans_lt
    apply hlt.trans_le
    exact Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_max_right _ _)
  rw [Nat.mod_eq_of_lt hscore] at hnat
  exact hnat.trans (Nat.mod_le _ _)


theorem shortBooleanBound_sound {kind : ScoreKind} {n h q upper : ℕ}
    (hc : shortBooleanBound kind n h q upper) (hn : n ≤ 63) :
    BoundForRows kind q n h upper := by
  intro w hw hholes
  obtain ⟨rank, cut, ha, hp⟩ := hw
  have hh : (shortCmp (shortHoleBits n (fun i => (w i).isNone)) (shortNumber (shortWidth n) h)).2 = true := by
    apply (shortCmp_spec _ _ (by rw [shortHoleBits_spec, shortNumber_length])).2.mpr
    rw [shortHoleBits_encode, hholes, shortNumber_value]
  have hb := hc (fun i => (w i).isNone) (fun i => (w i).getD false)
    (fun x y => decide (rank x < rank y)) hh (shortRawScreen_of_prefix hn ha hp)
  exact shortScoreBits_bound hn hb

end Erdos197Density.Rows

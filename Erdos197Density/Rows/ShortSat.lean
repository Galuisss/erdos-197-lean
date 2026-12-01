import Erdos197Density.Rows.Bounds
import Std.Tactic.BVDecide

/-! Finite comparison and score circuits for short rows with holes. -/

namespace Erdos197Density.Rows

open scoped BigOperators

/-- The low bits record the indicated finite Boolean function. -/
def shortBits (length : ℕ) (f : ℕ → Bool) : BitVec length :=
  BitVec.ofNat length (encodeWord (fun i : Fin length => f i.val))

@[simp] theorem shortBits_get {length i : ℕ} (f : ℕ → Bool) (hi : i < length) :
    (shortBits length f).getLsbD i = f i := by
  simp only [shortBits, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    encodeWord_testBit]

/-- A fixed-width sum, unfolded by the verified bit-vector checker. -/
def shortSum (f : ℕ → BitVec 16) : ℕ → BitVec 16
  | 0 => 0
  | n + 1 => shortSum f n + f n

theorem shortSum_ofNat (f : ℕ → ℕ) (n : ℕ) :
    shortSum (fun i => BitVec.ofNat 16 (f i)) n = BitVec.ofNat 16 (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simp [shortSum]
  | succ n ih => simp only [shortSum, ih, Finset.sum_range_succ, BitVec.ofNat_add]

def shortHoleCount {n : ℕ} (holes : BitVec n) : BitVec 16 :=
  shortSum (fun i => if holes.getLsbD i then 1 else 0) n

def shortPairScore {n : ℕ} (holes marks : BitVec n) (i j : ℕ) : BitVec 16 :=
  if holes.getLsbD i || holes.getLsbD j then 1
  else if marks.getLsbD i == marks.getLsbD j then 0 else 2

def shortSingleScore {n : ℕ} (holes marks : BitVec n) (q : ℕ) : BitVec 16 :=
  shortSum (fun i => shortPairScore holes marks i (i + q)) (n - q)

def shortIntegerScore {n : ℕ} (kind : ScoreKind) (holes marks : BitVec n) (q : ℕ) : BitVec 16 :=
  match kind with
  | .single => shortSingleScore holes marks q
  | .joint => 2 * shortSingleScore holes marks q + 4 * shortSingleScore holes marks (2 * q)

def shortPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap (fun y => (List.range y).map (fun x => (x, y)))

def shortTriples (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap (fun z => (List.range z).flatMap
    (fun y => (List.range y).map (fun x => (x, y, z))))

def shortAPs (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap (fun y => (List.range (min y (n - 1 - y))).map
    (fun d => (y - (d + 1), y, y + (d + 1))))

def shortComparison {n : ℕ} (comparisons : BitVec (n * n)) (x y : ℕ) : Bool :=
  comparisons.getLsbD (x * n + y)

/-- Prefix crossings, middle-extremum constraints, and transitivity. -/
def shortComparisonScreen {n : ℕ} (holes marks : BitVec n)
    (comparisons : BitVec (n * n)) : Bool :=
  (shortPairs n).all (fun (x, y) =>
    holes.getLsbD x || holes.getLsbD y ||
    (marks.getLsbD x == marks.getLsbD y) ||
    (shortComparison comparisons x y == marks.getLsbD x)) &&
  (shortAPs n).all (fun (x, y, z) =>
    holes.getLsbD x || holes.getLsbD y || holes.getLsbD z ||
    !(shortComparison comparisons x y == shortComparison comparisons y z)) &&
  (shortTriples n).all (fun (x, y, z) =>
    !(shortComparison comparisons x y == shortComparison comparisons y z) ||
    (shortComparison comparisons x y == shortComparison comparisons x z))

def ShortCircuitBound (kind : ScoreKind) (n h q upper : ℕ) : Prop :=
  ∀ holes marks : BitVec n, ∀ comparisons : BitVec (n * n),
    shortHoleCount holes = BitVec.ofNat 16 h →
    shortComparisonScreen holes marks comparisons = true →
    shortIntegerScore kind holes marks q ≤ BitVec.ofNat 16 upper

def shortHoles (length : ℕ) (w : ℕ → Option Bool) : BitVec length :=
  shortBits length (fun i => (w i).isNone)

def shortMarks (length : ℕ) (w : ℕ → Option Bool) : BitVec length :=
  shortBits length (fun i => (w i).getD false)

def shortComparisons (length : ℕ) (rank : ℕ → ℕ) : BitVec (length * length) :=
  shortBits (length * length) (fun i => decide (rank (i / length) < rank (i % length)))

theorem shortComparison_rank {n x y : ℕ} (rank : ℕ → ℕ) (hx : x < n) (hy : y < n) :
    shortComparison (shortComparisons n rank) x y = decide (rank x < rank y) := by
  have hn : 0 < n := by omega
  have hindex : x * n + y < n * n := by nlinarith
  simp only [shortComparison, shortComparisons, shortBits_get _ hindex]
  rw [show x * n + y = n * x + y by ring, Nat.mul_add_div hn, Nat.div_eq_of_lt hy]
  simp [Nat.add_mod, Nat.mod_eq_of_lt hy]

theorem shortSum_congr (n : ℕ) {f g : ℕ → BitVec 16}
    (h : ∀ i, i < n → f i = g i) : shortSum f n = shortSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [shortSum, shortSum, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem shortHoleCount_encode (n : ℕ) (w : ℕ → Option Bool) :
    shortHoleCount (shortHoles n w) = BitVec.ofNat 16 (indexHoleCount w n) := by
  unfold shortHoleCount indexHoleCount
  calc
    _ = shortSum (fun i => BitVec.ofNat 16 (if w i = none then 1 else 0)) n := by
      apply shortSum_congr
      intro i hi
      cases hwi : w i <;> simp [shortHoles, shortBits_get _ hi, hwi]
    _ = _ := shortSum_ofNat _ n

theorem shortSingleScore_encode (n q : ℕ) (w : ℕ → Option Bool) :
    shortSingleScore (shortHoles n w) (shortMarks n w) q = BitVec.ofNat 16 (indexScore w n q) := by
  unfold shortSingleScore indexScore
  calc
    _ = shortSum (fun i => BitVec.ofNat 16 (pairScore (w i) (w (i + q)))) (n - q) := by
      apply shortSum_congr
      intro i hi
      have hi₀ : i < n := by omega
      have hi₁ : i + q < n := by omega
      cases hwi : w i <;> cases hwj : w (i + q) <;>
        simp [shortPairScore, shortHoles, shortMarks, shortBits_get _ hi₀, shortBits_get _ hi₁,
          hwi, hwj, pairScore]
      split_ifs <;> simp_all
    _ = _ := shortSum_ofNat _ (n - q)

theorem shortIntegerScore_encode (kind : ScoreKind) (n q : ℕ) (w : ℕ → Option Bool) :
    shortIntegerScore kind (shortHoles n w) (shortMarks n w) q =
      BitVec.ofNat 16 (indexIntegerScore kind w n q) := by
  cases kind <;> simp only [shortIntegerScore, shortSingleScore_encode,
    indexIntegerScore, indexJointScore, BitVec.ofNat_add, BitVec.ofNat_mul]
  rfl

theorem shortComparisonScreen_of_prefix {n : ℕ} {w : ℕ → Option Bool}
    {rank : ℕ → ℕ} {cut : ℕ}
    (ha : Admissible (present (fun i : Fin n => w i.val)) rank)
    (hp : IsPrefix (fun i : Fin n => w i.val) rank cut) :
    shortComparisonScreen (shortHoles n w) (shortMarks n w) (shortComparisons n rank) = true := by
  have member (i : ℕ) (hi : i < n) (b : Bool) (hb : w i = some b) :
      i ∈ present (fun i : Fin n => w i.val) := ⟨hi, by simp [hb]⟩
  have hprefix (i : ℕ) (hi : i < n) (b : Bool) (hb : w i = some b) :
      b = true ↔ rank i < cut := hp ⟨i, hi⟩ b hb
  simp only [shortComparisonScreen, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply List.all_eq_true.mpr
    rintro ⟨x, y⟩ hxy
    simp only [shortPairs, List.mem_flatMap, List.mem_range, List.mem_map,
      Prod.mk.injEq] at hxy
    obtain ⟨y', hy, x', hx, he⟩ := hxy
    rcases he with ⟨rfl, rfl⟩
    have hx' : x' < n := hx.trans hy
    rw [shortComparison_rank rank hx' hy]
    simp only [shortHoles, shortMarks, shortBits_get _ hx', shortBits_get _ hy]
    cases hwx : w x' with
    | none => simp
    | some bx =>
      cases hwy : w y' with
      | none => simp
      | some byy =>
        have hpx := hprefix x' hx' bx hwx
        have hpy := hprefix y' hy byy hwy
        cases bx <;> cases byy <;> simp only [Bool.false_eq_true, false_iff,
          true_iff] at hpx hpy <;> simp <;> omega
  · apply List.all_eq_true.mpr
    rintro ⟨x, y, z⟩ hxyz
    simp only [shortAPs, List.mem_flatMap, List.mem_range, List.mem_map,
      Prod.mk.injEq] at hxyz
    obtain ⟨y', hy, d, hd, he⟩ := hxyz
    rcases he with ⟨rfl, rfl, rfl⟩
    have hx : y' - (d + 1) < n := by omega
    have hz : y' + (d + 1) < n := by omega
    rw [shortComparison_rank rank hx hy, shortComparison_rank rank hy hz]
    simp only [shortHoles, shortBits_get _ hx, shortBits_get _ hy, shortBits_get _ hz]
    cases hwx : w (y' - (d + 1)) with
    | none => simp
    | some bx =>
      cases hwy : w y' with
      | none => simp
      | some byy =>
        cases hwz : w (y' + (d + 1)) with
        | none => simp
        | some bz =>
          have hm := ha.mid _ _ _ (member _ hx bx hwx) (member _ hy byy hwy)
            (member _ hz bz hwz) (by omega) (by omega)
          have hne : rank (y' - (d + 1)) ≠ rank y' := by
            intro he
            have := ha.inj (member _ hx bx hwx) (member _ hy byy hwy) he
            omega
          by_cases h₁ : rank (y' - (d + 1)) < rank y' <;>
            by_cases h₂ : rank y' < rank (y' + (d + 1)) <;>
            simp_all <;> omega
  · apply List.all_eq_true.mpr
    rintro ⟨x, y, z⟩ hxyz
    simp only [shortTriples, List.mem_flatMap, List.mem_range, List.mem_map,
      Prod.mk.injEq] at hxyz
    obtain ⟨z', hz, y', hy, x', hx, he⟩ := hxyz
    rcases he with ⟨rfl, rfl, rfl⟩
    have hy' : y' < n := hy.trans hz
    have hx' : x' < n := (hx.trans hy).trans hz
    rw [shortComparison_rank rank hx' hy', shortComparison_rank rank hy' hz,
      shortComparison_rank rank hx' hz]
    by_cases h₁ : rank x' < rank y' <;> by_cases h₂ : rank y' < rank z' <;>
      by_cases h₃ : rank x' < rank z' <;> simp_all <;> omega

private theorem short_indexScore_le (w : ℕ → Option Bool) (n q : ℕ) :
    indexScore w n q ≤ 2 * (n - q) := by
  calc
    _ ≤ ∑ _i ∈ Finset.range (n - q), (2 : ℕ) :=
      Finset.sum_le_sum (fun _ _ => pairScore_le_two _ _)
    _ = _ := by simp [Nat.mul_comm]

theorem ShortCircuitBound.boundForRows {kind : ScoreKind} {n h q upper : ℕ}
    (hc : ShortCircuitBound kind n h q upper) (hn : n ≤ 63) :
    BoundForRows kind q n h upper := by
  intro w hw hholes
  obtain ⟨rank, cut, ha, hp⟩ := hw
  have hh : shortHoleCount (shortHoles n w) = BitVec.ofNat 16 h := by
    rw [shortHoleCount_encode, hholes]
  have hb := hc (shortHoles n w) (shortMarks n w) (shortComparisons n rank)
    hh (shortComparisonScreen_of_prefix ha hp)
  rw [shortIntegerScore_encode] at hb
  have hscore : indexIntegerScore kind w n q < 2 ^ 16 := by
    have h₁ := short_indexScore_le w n q
    have h₂ := short_indexScore_le w n (2 * q)
    cases kind <;> simp only [indexIntegerScore, indexJointScore] <;> norm_num <;> omega
  have hnat := BitVec.le_def.mp hb
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hscore, BitVec.toNat_ofNat] at hnat
  exact hnat.trans (Nat.mod_le _ _)

end Erdos197Density.Rows

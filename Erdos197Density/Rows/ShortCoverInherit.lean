import Erdos197Density.Rows.ShortCoverPacked

/-! A longer single-gap counterexample must cross each present end edge when the
shorter row already has the requested bound. -/

namespace Erdos197Density.Rows.ShortCover
open scoped BigOperators

private theorem end_crossings {n q h u : ℕ} {w : ℕ → Option Bool} (hq : q ≤ n)
    (prev : BoundForRows .single q n h u) (hw : RealizableRow (n+1) w)
    (hh : indexHoleCount w (n+1) = h) (hexcess : u < indexScore w (n+1) q) :
    (w 0 ≠ none → 0 < pairScore (w 0) (w q)) ∧
    (w n ≠ none → 0 < pairScore (w (n-q)) (w n)) := by
  have width : n+1-q = (n-q)+1 := by omega
  constructor
  · intro h0
    have count := hh
    rw [indexHoleCount, Finset.sum_range_succ'] at count
    have count' : indexHoleCount (fun i => w (1+i)) n = h := by
      simpa [indexHoleCount, h0, Nat.add_comm 1] using count
    have hb := prev _ (hw.drop 1 n (by omega)) count'
    change indexScore (fun i => w (1+i)) n q ≤ u at hb
    rw [indexScore, width, Finset.sum_range_succ'] at hexcess
    simp only [Nat.zero_add] at hexcess
    have htail : (∑ i ∈ Finset.range (n-q), pairScore (w (i+1)) (w (i+1+q))) ≤ u := by
      simpa [indexScore, Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm] using hb
    omega
  · intro hn
    have count := hh
    rw [indexHoleCount, Finset.sum_range_succ] at count
    have hb := prev _ (hw.take n (by omega)) (by simpa [indexHoleCount, hn] using count)
    change indexScore w n q ≤ u at hb
    rw [indexScore, width, Finset.sum_range_succ, Nat.sub_add_cancel hq] at hexcess
    unfold indexScore at hb
    omega

def endCube (n q : ℕ) (a b c d : Bool) : Cube :=
  let empty : Cube := ⟨0,0⟩
  (((empty.assign 0 a).assign q b).assign (n-q) c).assign n d

def Cube.swap (c : Cube) : Cube := ⟨c.no,c.yes⟩

private theorem matches_swap {c : Cube} {marks : ℕ → Bool} (hm : c.Matches marks true) :
    c.swap.Matches marks false := ⟨hm.2,hm.1⟩

private theorem endCube_matches (n q : ℕ) (marks : ℕ → Bool) :
    (endCube n q (marks 0) (marks q) (marks (n-q)) (marks n)).Matches marks true := by
  have h : Cube.Matches ⟨0,0⟩ marks true := by constructor <;> simp
  simpa only [endCube, beq_true] using
    (Cube.matches_assign (Cube.matches_assign (Cube.matches_assign (Cube.matches_assign h 0) q) (n-q)) n)

private theorem disjoint_marks {c : Cube} {marks : ℕ → Bool} (hm : c.Matches marks true) :
    c.yes &&& c.no = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  apply Bool.eq_false_of_not_eq_true
  intro hp
  obtain ⟨hy,hn⟩ := Bool.and_eq_true_iff.mp hp
  have hf := (hm.1 i hy).symm.trans (hm.2 i hn)
  contradiction

def CubeFamily.EndsCovered (t : CubeFamily) (roots : List ℕ) (n q holes : ℕ) : Prop :=
  ∀ a b c d : Bool,
    (holes.testBit 0 = false → holes.testBit q = false → a ≠ b) →
    (holes.testBit (n-q) = false → holes.testBit n = false → c ≠ d) →
    (endCube n q a b c d).yes &&& (endCube n q a b c d).no = 0 →
    roots.any (fun i => let seed := endCube n q a b c d
      decide (i < t.size) && ((t.cube i).sub seed || (t.cube i).sub seed.swap)) = true

abbrev EndsCovered (t : Table) := t.family.EndsCovered

instance (t : CubeFamily) (roots : List ℕ) (n q holes : ℕ) : Decidable (t.EndsCovered roots n q holes) := by
  unfold CubeFamily.EndsCovered
  infer_instance

theorem CubeFamily.fixedAfterOfBounds {t : CubeFamily} {n q h u holes : ℕ} {roots : List ℕ}
    (prev : BoundForRows .single q n h u) (hq : q ≤ n) (count : shortMaskCount (n+1) holes = h)
    (sound : t.Bounds ⟨.single,n+1,q,u⟩ holes)
    (cover : t.EndsCovered roots n q holes) :
    ShortFixedSemanticBound .single (n+1) q u holes := by
  intro marks rank cut ha hp
  let w := shortMaskRow holes marks
  have hw : RealizableRow (n+1) w := by
    refine ⟨rank,cut, ?_, ?_⟩
    · rwa [shortMaskRow_present]
    · intro i b hb
      by_cases hi : holes.testBit i.val = false
      · have he : marks i.val = b := by simpa [w, shortMaskRow, hi] using hb
        exact he ▸ hp i hi
      · have ht : holes.testBit i.val = true := by cases hbit : holes.testBit i.val <;> simp_all
        simp [w,shortMaskRow,ht] at hb
  have hh : indexHoleCount w (n+1) = h := by
    rw [← shortHoleSum_encode, shortMaskRow_holes]
    exact count
  by_contra! hexcess
  change u < indexScore w (n+1) q at hexcess
  obtain ⟨left,right⟩ := end_crossings hq prev hw hh hexcess
  have l (h0 : holes.testBit 0 = false) (h1 : holes.testBit q = false) : marks 0 ≠ marks q := by
    have hl := left (by simp [w,shortMaskRow,h0])
    intro he
    simp [w,shortMaskRow,h0,h1,he,pairScore] at hl
  have r (h0 : holes.testBit (n-q) = false) (h1 : holes.testBit n = false) : marks (n-q) ≠ marks n := by
    have hr := right (by simp [w,shortMaskRow,h1])
    intro he
    simp [w,shortMaskRow,h0,h1,he,pairScore] at hr
  have hm := endCube_matches n q marks
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp (cover _ _ _ _ l r (disjoint_marks hm))
  obtain ⟨hsize,hsub⟩ := Bool.and_eq_true_iff.mp hi
  have close {color : Bool} (hc : (t.cube i).Matches marks color) : False :=
    (Nat.not_le_of_gt hexcess) (sound ha (fun j hj => hp ⟨j,hj.1⟩ hj.2)
      i (of_decide_eq_true hsize) hc)
  rcases Bool.or_eq_true_iff.mp hsub with hs | hs
  · exact close (Cube.matches_sub hs hm)
  · exact close (Cube.matches_sub hs (matches_swap hm))

theorem Table.fixedAfter {t : Table} {g : Geometry} {n q h u holes : ℕ} {roots : List ℕ}
    (prev : BoundForRows .single q n h u) (hq : q ≤ n) (count : shortMaskCount (n+1) holes = h)
    (geom : ∀ j, j < g.size → g.check j = true)
    (checks : ∀ i, i < t.size → t.check g ⟨.single,n+1,q,u⟩ holes i = true)
    (cover : EndsCovered t roots n q holes) :
    ShortFixedSemanticBound .single (n+1) q u holes :=
  CubeFamily.fixedAfterOfBounds (t := t.family) prev hq count (by intro rank ha marks cut hp i hi color hm; exact t.sound geom checks ha hp i hi hm) cover

end Erdos197Density.Rows.ShortCover

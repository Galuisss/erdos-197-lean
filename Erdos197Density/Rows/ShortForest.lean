import Erdos197Density.Rows.ShortForestData

/-! Kernel checks for comparison forests built from primitive odd reflections. -/

namespace Erdos197Density.Rows

def flipComparison (flip : Bool) (p : Comparison) : Comparison :=
  if flip then (p.2, p.1) else p

theorem SameComparison.flip {rank : ℕ → ℕ} {p q : Comparison}
    (h : SameComparison rank p q) (flip : Bool) :
    SameComparison rank (flipComparison flip p) (flipComparison flip q) := by
  cases flip
  · exact h
  · exact ⟨h.2, h.1⟩

def ShortForestNode.basePair (node : ShortForestNode) : Comparison :=
  flipComparison node.flip (node.a, node.a + node.b * node.d)

def ShortForestNode.reflectedPair (node : ShortForestNode) : Comparison :=
  flipComparison node.flip (node.a + 2 * node.i * node.d, node.a + node.b * node.d)

def ShortForestPairValid (forest : ShortComparisonForest) (p : Comparison) : Prop :=
  p.1 < forest.length ∧ p.2 < forest.length ∧
    forest.mask.testBit p.1 = false ∧ forest.mask.testBit p.2 = false ∧ p.1 ≠ p.2

instance (forest : ShortComparisonForest) (p : Comparison) : Decidable (ShortForestPairValid forest p) := by
  unfold ShortForestPairValid
  infer_instance

def checkShortForestEdge (forest : ShortComparisonForest) (node parent : ShortForestNode) : Bool :=
  decide (Odd node.b ∧ 0 < node.d ∧ node.i ≤ node.b ∧
    node.a + 2 * node.b * node.d < forest.length ∧
    forest.mask.testBit (node.a + node.b * node.d) = false ∧
    ((node.p = node.reflectedPair ∧ parent.p = node.basePair) ∨
      (node.p = node.basePair ∧ parent.p = node.reflectedPair))) &&
    (List.range (node.b + 1)).all (fun k =>
      decide (forest.mask.testBit (node.a + 2 * k * node.d) = false))

def checkShortForestNode (forest : ShortComparisonForest) (index : ℕ) : Bool :=
  let node := forest.node index
  decide (ShortForestPairValid forest node.p) &&
    if node.parent = index then decide (node.root = index) else
      decide (node.parent < index ∧ node.root = (forest.node node.parent).root) &&
        checkShortForestEdge forest node (forest.node node.parent)

def checkShortComparisonForest (forest : ShortComparisonForest) : Bool :=
  (List.range forest.size).all (checkShortForestNode forest)

theorem checkShortForestNode_present {forest : ShortComparisonForest} {index : ℕ}
    (hcheck : checkShortForestNode forest index = true) :
    (forest.node index).p.1 ∈ MaskPresent forest.length forest.mask ∧
      (forest.node index).p.2 ∈ MaskPresent forest.length forest.mask ∧
        (forest.node index).p.1 ≠ (forest.node index).p.2 := by
  have hpair := of_decide_eq_true (Bool.and_eq_true_iff.mp hcheck).1
  obtain ⟨h₁, h₂, hm₁, hm₂, hne⟩ := hpair
  exact ⟨⟨h₁, hm₁⟩, ⟨h₂, hm₂⟩, hne⟩

theorem checkShortForestEdge_sound {forest : ShortComparisonForest} {rank : ℕ → ℕ}
    (ha : Admissible (MaskPresent forest.length forest.mask) rank)
    {node parent : ShortForestNode} (hcheck : checkShortForestEdge forest node parent = true) :
    SameComparison rank node.p parent.p := by
  obtain ⟨hparameters, hmask⟩ := Bool.and_eq_true_iff.mp hcheck
  obtain ⟨hb, hd, hi, hbound, hcenter, hpairs⟩ := of_decide_eq_true hparameters
  have hbound' : node.a + 2 * (node.b * node.d) < forest.length := by
    simpa only [Nat.mul_assoc] using hbound
  have hc : node.a + node.b * node.d ∈ MaskPresent forest.length forest.mask :=
    ⟨by omega, hcenter⟩
  have hrow (k : ℕ) (hk : k ≤ node.b) :
      node.a + 2 * k * node.d ∈ MaskPresent forest.length forest.mask := by
    have hm := of_decide_eq_true (List.all_eq_true.mp hmask k (List.mem_range.mpr (by omega)))
    have hmul := Nat.mul_le_mul_right node.d hk
    refine ⟨?_, hm⟩
    simpa only [Nat.mul_assoc] using
      (show node.a + 2 * (k * node.d) < forest.length by omega)
  have href := (sameComparison_reflection ha node.a node.b node.d node.i hb hd hc hrow hi).flip node.flip
  change SameComparison rank node.reflectedPair node.basePair at href
  rcases hpairs with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · rw [hn, hp]
    exact href
  · rw [hn, hp]
    exact href.symm

theorem checkShortForest_root_le_of_nodes {forest : ShortComparisonForest}
    (hchecks : ∀ index, index < forest.size → checkShortForestNode forest index = true) :
    ∀ index, index < forest.size → (forest.node index).root ≤ index := by
  intro index
  induction index using Nat.strong_induction_on with
  | h index ih =>
    intro hindex
    have hc := (Bool.and_eq_true_iff.mp (hchecks index hindex)).2
    by_cases hp : (forest.node index).parent = index
    · rw [ite_eq_left hp] at hc
      exact (of_decide_eq_true hc).le
    · rw [ite_eq_right hp] at hc
      obtain ⟨hparent, _⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hlt, hroot⟩ := of_decide_eq_true hparent
      rw [hroot]
      exact (ih _ hlt (hlt.trans hindex)).trans hlt.le

theorem checkShortForest_sound_of_nodes {forest : ShortComparisonForest} {rank : ℕ → ℕ}
    (ha : Admissible (MaskPresent forest.length forest.mask) rank)
    (hchecks : ∀ index, index < forest.size → checkShortForestNode forest index = true) :
    ∀ index, index < forest.size →
      SameComparison rank (forest.node index).p (forest.node (forest.node index).root).p := by
  intro index
  induction index using Nat.strong_induction_on with
  | h index ih =>
    intro hindex
    have hc := (Bool.and_eq_true_iff.mp (hchecks index hindex)).2
    by_cases hp : (forest.node index).parent = index
    · rw [ite_eq_left hp] at hc
      have hroot := of_decide_eq_true hc
      rw [hroot]
      exact SameComparison.refl rank _
    · rw [ite_eq_right hp] at hc
      obtain ⟨hparent, hedge⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hlt, hroot⟩ := of_decide_eq_true hparent
      have h₁ := checkShortForestEdge_sound ha hedge
      have h₂ := ih _ hlt (hlt.trans hindex)
      rw [hroot]
      exact h₁.trans h₂

theorem checkShortForest_root_lt_of_nodes {forest : ShortComparisonForest}
    (hchecks : ∀ index, index < forest.size → checkShortForestNode forest index = true)
    {index : ℕ} (hindex : index < forest.size) : (forest.node index).root < forest.size :=
  (checkShortForest_root_le_of_nodes hchecks index hindex).trans_lt hindex

theorem checkShortComparisonForest_nodes {forest : ShortComparisonForest}
    (hcheck : checkShortComparisonForest forest = true) :
    ∀ index, index < forest.size → checkShortForestNode forest index = true := by
  intro index hindex
  exact List.all_eq_true.mp hcheck index (List.mem_range.mpr hindex)

theorem checkShortComparisonForest_sound {forest : ShortComparisonForest} {rank : ℕ → ℕ}
    (ha : Admissible (MaskPresent forest.length forest.mask) rank)
    (hcheck : checkShortComparisonForest forest = true) :
    ∀ index, index < forest.size →
      SameComparison rank (forest.node index).p (forest.node (forest.node index).root).p :=
  checkShortForest_sound_of_nodes ha (checkShortComparisonForest_nodes hcheck)

end Erdos197Density.Rows

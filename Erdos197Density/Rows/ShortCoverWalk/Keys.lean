import Erdos197Density.Rows.ShortCoverWalk.TraceSound
import Erdos197Density.Rows.ShortCoverWalk.Branches

namespace Erdos197Density.Rows.ShortCover.WalkTable
open Walk Leaves

def geoPair (t : Inputs) (i : ℕ) := pairAt t.geom t.gw i 0
def geoRoot (t : Inputs) (i : ℕ) := pairAt t.geom t.gw i 12

def ValidKey (t : Inputs) (rank : ℕ → ℕ) (i : ℕ) : Prop :=
  (geoPair t i).1 ∈ MaskPresent t.len t.holes ∧ (geoPair t i).2 ∈ MaskPresent t.len t.holes ∧
  SameComparison rank (geoPair t i) (geoRoot t i)

private theorem field_change {x w i j a b bits : ℕ}
    (h : ∀ k<bits, x.testBit (w*(a+k)+i) = x.testBit (w*(b+k)+j)) :
    field x w i a bits = field x w j b bits := by
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p<bits <;> simp [field,readBits_bit,hp,h p]

private theorem reversed_fields (d : Trace.Data) (hf : Trace.flipped d = true)
    {i : ℕ} (hi : i<d.count) {a b : ℕ} (ha : a+6 ≤ 24)
    (dest : ∀ k<6, (if (a+k)%12<6 then a+k+6 else a+k-6) = b+k) :
    field d.keys d.width (d.count+i) a 6 = field d.keys d.width i b 6 := by
  apply field_change
  intro k hk
  have e := eq_of_beq (List.all_eq_true.mp hf (a+k) (List.mem_range.mpr (by omega)))
  change col d.keys d.width d.count (a+k) d.count =
    col d.keys d.width d.count (if (a+k)%12<6 then a+k+6 else a+k-6) 0 at e
  rw [dest k hk] at e
  have bit := congrArg (fun z : ℕ => z.testBit i) e
  simpa only [col_bit,hi,decide_true,Bool.true_and,Nat.add_zero,Nat.add_assoc] using bit

theorem source_valid {t : Inputs} {rank : ℕ → ℕ} (ha : Admissible (MaskPresent t.len t.holes) rank)
    (hc : t.paths = true) {i : ℕ} (hi : i<2*t.g) : ValidKey t rank i := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2
  let d : Trace.Data := ⟨t.g,t.gw,t.geom,t.geometry⟩
  change Trace.check d t.len t.holes t.missing = true at h
  have first {r} (hr : r<t.g) : ValidKey t rank r := by
    obtain ⟨x,y,z⟩ := Trace.firstHalf ha h hr
    rw [Trace.point_eq hr 0] at x y z
    rw [Trace.point_eq hr 2] at z
    exact ⟨x,y,z⟩
  by_cases small : i<t.g
  · exact first small
  let r := i-t.g
  have hr : r<t.g := by dsimp [r]; omega
  have eq : i=t.g+r := by dsimp [r]; omega
  obtain ⟨x,y,z⟩ := first hr
  simp only [Trace.check,Bool.and_eq_true_iff] at h
  have flip : Trace.flipped d = true := h.1.1.1.1.2
  have f (a b : ℕ) (ha₁ : a+6≤24) (hb : ∀ k<6, (if (a+k)%12<6 then a+k+6 else a+k-6)=b+k) :=
    reversed_fields d flip hr ha₁ hb
  have swap (s : ℕ) (hs : s=0 ∨ s=12) :
      pairAt t.geom t.gw i s = (pairAt t.geom t.gw r s).swap := by
    rw [eq]
    apply Prod.ext
    · apply f
      · omega
      · rcases hs with rfl | rfl <;> intro k hk <;> split <;> omega
    · apply f
      · omega
      · rcases hs with rfl | rfl <;> intro k hk <;> split <;> omega
  change _ ∧ _ ∧ SameComparison rank (pairAt t.geom t.gw i 0) (pairAt t.geom t.gw i 12)
  refine ⟨?_,?_,?_⟩
  · change (pairAt _ _ _ 0).1 ∈ _; rw [swap _ (Or.inl rfl)]; exact y
  · change (pairAt _ _ _ 0).2 ∈ _; rw [swap _ (Or.inl rfl)]; exact x
  · rw [swap _ (Or.inl rfl),swap _ (Or.inr rfl)]
    exact z.flip true

theorem lookup_valid {t : Inputs} {rank : ℕ → ℕ} (ha : Admissible (MaskPresent t.len t.holes) rank)
    (hc : t.paths = true) {i : ℕ} (lo : 2*t.g ≤ i) (hi : i<2*t.g+2*t.n) : ValidKey t rank i := by
  have whole := hc
  simp only [Inputs.paths,Bool.and_eq_true_iff,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨join,tagS⟩,tagR⟩,tagP⟩,walk⟩,opp⟩ := hc
  obtain ⟨j,hj,loc,agree⟩ := lookup join lo hi
  have readTag : t.geom.testBit (t.gw*24+i) = true := by
    have z := congrArg (fun x : ℕ => x.testBit (i-2*t.g)) tagR
    have bound : i-2*t.g<2*t.n := by omega
    simpa [col_bit,bound,Nat.add_assoc,Nat.add_sub_of_le lo,Nat.testBit_two_pow_sub_one] using z
  have src : j<2*t.g := by
    rcases loc with ok | pad
    · exact ok
    · have z := congrArg (fun x : ℕ => x.testBit (j-(2*t.g+2*t.n))) tagP
      have bound : j-(2*t.g+2*t.n)<t.gw-2*t.g-2*t.n := by omega
      have off : (2*t.g+2*t.n)+(j-(2*t.g+2*t.n))=j := by omega
      have e := agree 24 (by decide)
      simp [col_bit,bound,Nat.add_assoc,off,← e,readTag] at z
  obtain ⟨x,y,z⟩ := source_valid ha whole src
  have same (s : ℕ) (hs : s=0 ∨ s=12) : pairAt t.geom t.gw i s = pairAt t.geom t.gw j s := by
    apply Prod.ext <;> apply field_ext <;> intro p hp <;> exact agree _ (by rcases hs with rfl | rfl <;> omega)
  unfold ValidKey geoPair geoRoot
  rw [same _ (Or.inl rfl), same _ (Or.inr rfl)]
  exact ⟨x,y,z⟩

end Erdos197Density.Rows.ShortCover.WalkTable

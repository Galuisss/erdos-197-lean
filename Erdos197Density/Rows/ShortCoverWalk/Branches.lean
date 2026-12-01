import Erdos197Density.Rows.ShortCoverWalk.Splits

namespace Erdos197Density.Rows.ShortCover.WalkTable
open Walk

def family (t : Inputs) : CubeFamily := ⟨t.n, cube t.cubes t.w t.k t.len⟩
def key (t : Inputs) (i : ℕ) := field t.cubes t.w i 0 t.k

theorem shape_parts {t : Inputs} (hc : t.shape = true) :
    t.len ≤ 63 ∧ 3*t.n ≤ t.w ∧ 2*t.g+2*t.n ≤ t.gw ∧
    t.k+2*t.len ≤ 2^t.colsLog ∧ t.len ≤ 2^t.lenLog ∧ t.used ≤ t.full := by
  simpa only [Inputs.shape,Bool.and_eq_true_iff,decide_eq_true_eq, and_assoc] using hc

theorem smaller_child {t : Inputs} (hs : t.shape = true) (h : t.splits = true)
    {i r : ℕ} (hi : i<t.n) (hv : t.split.testBit i = true)
    (side : r=t.n ∨ r=2*t.n) :
    ∃ j < t.n, key t j < key t i ∧ (family t).cube j = (family t).cube (r+i) := by
  obtain ⟨_,hw,_,cols,_,_⟩ := shape_parts hs
  simp only [Inputs.splits,Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨join,lo⟩,hi'⟩,_⟩,pad⟩ := h
  have lt : key t (r+i) < key t i := by
    rcases side with rfl | rfl
    · exact earlier lo hv
    · exact earlier hi' hv
  have start : t.n ≤ r+i := by rcases side with h | h <;> omega
  have end_ : r+i < t.n+2*t.n := by rcases side with h | h <;> omega
  obtain ⟨j,hj,loc,e⟩ := lookup join start end_
  have label : key t (r+i) = key t j := field_ext (fun p hp => e _ (by omega))
  rw [label] at lt
  have real : j<t.n := by
    rcases loc with yes | padded
    · exact yes
    · have ge : key t i ≤ key t j := by
        apply Nat.le_of_testBit
        intro p on_
        simp only [key,field,readBits_bit,Bool.and_eq_true_iff,decide_eq_true_eq] at on_ ⊢
        obtain ⟨hp,_⟩ := on_
        have hc := List.all_eq_true.mp pad p (List.mem_range.mpr hp)
        have hit := bit_of_subset hc ((mask_bit (t.w-3*t.n) (3*t.n) j).mpr (by omega))
        exact ⟨hp,by simpa [col_bit,hj] using hit⟩
      omega
  refine ⟨j,real,lt,?_⟩
  change cube _ _ _ _ _ = cube _ _ _ _ _
  unfold cube
  congr 1 <;> apply field_ext <;> intro p hp <;> exact (e _ (by omega)).symm

theorem split_children {t : Inputs} (hs : t.shape = true) (h : t.splits = true)
    {i : ℕ} (hi : i<t.n) (hv : t.split.testBit i = true)
    {marks : ℕ → Bool} {color : Bool} (hm : ((family t).cube i).Matches marks color) :
    ∃ j < t.n, key t j < key t i ∧ ((family t).cube j).Matches marks color := by
  obtain ⟨_,hw,_,_,width,used⟩ := shape_parts hs
  have hsplit : t.split < 2^t.w := by
    have h₁ : t.split ≤ t.used := Nat.le_of_testBit (fun p hp => by simp [Inputs.used,hp])
    have h₂ : t.full < 2^t.n := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    exact ((h₁.trans used).trans_lt h₂).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have localCheck := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  obtain ⟨p,_,follow⟩ := refine_split hw hi width hsplit hv localCheck
  obtain ⟨yes,no⟩ := follow hm
  by_cases e : marks p=color
  · obtain ⟨j,bound,lt,eq⟩ := smaller_child hs h hi hv (Or.inl rfl)
    exact ⟨j,bound,lt,eq ▸ yes e⟩
  · obtain ⟨j,bound,lt,eq⟩ := smaller_child hs h hi hv (Or.inr rfl)
    exact ⟨j,bound,lt,eq ▸ no e⟩

end Erdos197Density.Rows.ShortCover.WalkTable

import Erdos197Density.Rows.ShortFixed

/-! Hole masks enumerated by their low bit. -/

namespace Erdos197Density.Rows

/-- The zero low-bit branch precedes the one low-bit branch. -/
def holeMasks : ℕ → ℕ → List ℕ
  | 0, 0 => [0]
  | 0, _ + 1 => []
  | n + 1, 0 => (holeMasks n 0).map (Nat.bit false)
  | n + 1, h + 1 =>
      (holeMasks n (h + 1)).map (Nat.bit false) ++ (holeMasks n h).map (Nat.bit true)

@[simp] theorem shortMaskCount_bit (n mask : ℕ) (b : Bool) :
    shortMaskCount (n + 1) (Nat.bit b mask) = b.toNat + shortMaskCount n mask := by
  simp [shortMaskCount, List.range_succ_eq_map, List.map_map, Function.comp_def,
    Nat.testBit_bit_succ]

private theorem bit_eq_iff {b c : Bool} {m k : ℕ} :
    Nat.bit b m = Nat.bit c k ↔ b = c ∧ m = k := by
  constructor
  · intro h
    exact ⟨by simpa only [Nat.testBit_bit_zero] using congrArg (fun x => x.testBit 0) h,
      by simpa only [Nat.div2_bit] using congrArg Nat.div2 h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem bit_mem_map (b c : Bool) (mask : ℕ) (l : List ℕ) :
    Nat.bit b mask ∈ l.map (Nat.bit c) ↔ b = c ∧ mask ∈ l := by
  simp only [List.mem_map, bit_eq_iff]
  constructor
  · rintro ⟨m, hm, hcb, rfl⟩
    exact ⟨hcb.symm, hm⟩
  · rintro ⟨rfl, hm⟩
    exact ⟨mask, hm, rfl, rfl⟩

private theorem bit_lt_two_pow (m n : ℕ) (b : Bool) :
    Nat.bit b m < 2 ^ (n + 1) ↔ m < 2 ^ n := by
  cases b <;> simp only [Nat.bit_false, Nat.bit_true, pow_succ] <;> omega

@[simp] theorem mem_holeMasks {n h mask : ℕ} :
    mask ∈ holeMasks n h ↔ mask < 2 ^ n ∧ shortMaskCount n mask = h := by
  induction n generalizing h mask with
  | zero =>
      cases h <;> simp [holeMasks, shortMaskCount]
  | succ n ih =>
      cases mask using Nat.bitCasesOn with
      | bit b mask =>
          cases h <;> cases b <;>
            simp only [holeMasks, List.mem_append, bit_mem_map, bit_lt_two_pow,
              shortMaskCount_bit, ih] <;> simp
          omega

theorem holeMasks_nodup (n h : ℕ) : (holeMasks n h).Nodup := by
  have hinj (b : Bool) : Function.Injective (Nat.bit b) :=
    fun _ _ he => (bit_eq_iff.mp he).2
  induction n generalizing h with
  | zero => cases h <;> simp [holeMasks]
  | succ n ih =>
      cases h with
      | zero => exact (ih 0).map (hinj false)
      | succ h =>
          rw [holeMasks, List.nodup_append]
          refine ⟨(ih (h + 1)).map (hinj false), (ih h).map (hinj true), ?_⟩
          intro a ha b hb he
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
          have hf := (bit_eq_iff.mp he).1
          contradiction

@[simp] theorem holeMasks_length (n h : ℕ) : (holeMasks n h).length = n.choose h := by
  induction n generalizing h with
  | zero => cases h <;> simp [holeMasks]
  | succ n ih =>
      cases h <;> simp [holeMasks, ih, Nat.choose_succ_succ, Nat.add_comm]

/-- Assemble per-mask semantic certificates over the combinatorial mask list. -/
theorem holeMasks_boundForRows {kind : ScoreKind} {n h q upper : ℕ}
    (hc : ∀ mask ∈ holeMasks n h, ShortFixedSemanticBound kind n q upper mask) :
    BoundForRows kind q n h upper := by
  apply fixed_masks_boundForRows
  intro mask hlt hcount
  exact hc mask (mem_holeMasks.mpr ⟨hlt, hcount⟩)

end Erdos197Density.Rows

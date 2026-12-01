import Erdos197Density.Rows.ShortCoverWalk.Columns

namespace Erdos197Density.Rows.ShortCover.WalkTable
open Compact Leaves

def amount (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => (x.testBit i).toNat + amount i xs

theorem compress_sum (i : ℕ) (xs : List ℕ) (b : ℕ) (cs : List ℕ) :
    ((compress xs b cs).1.testBit i).toNat + 2*amount i (compress xs b cs).2 =
      amount i xs + (b.testBit i).toNat + 2*amount i cs := by
  induction xs, b, cs using compress.induct with
  | case1 => simp [compress,amount]
  | case2 a b cs =>
    simp only [compress,amount,Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> simp <;> omega
  | case3 a b rest c cs z ih =>
    dsimp only [z] at ih
    rw [compress, ih]
    simp only [amount,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor]
    cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> simp <;> omega

theorem scoreDigits_sound (i fuel need ge : ℕ) (rest extra : List ℕ)
    (hn : need < 2^fuel) (hc : (scoreDigits fuel need ge rest extra).testBit i = true) :
    need + (!ge.testBit i).toNat ≤ amount i rest + 2*amount i extra := by
  induction fuel generalizing need ge rest extra with
  | zero =>
    have z : need=0 := by simpa using hn
    change ge.testBit i = true at hc
    simp [z,hc]
  | succ fuel ih =>
    generalize eq : compress rest 0 extra = s at hc
    have bal := compress_sum i rest 0 extra
    rw [eq] at bal
    simp only [Nat.zero_testBit,Bool.toNat_false,Nat.add_zero] at bal
    have small : need/2 < 2^fuel := by rw [pow_succ] at hn; omega
    rw [scoreDigits,eq] at hc
    have prev := ih _ _ _ _ small hc
    simp only [amount,Nat.mul_zero,Nat.add_zero] at prev
    cases h : ge.testBit i <;> cases v : s.1.testBit i <;> by_cases d : need%2=1 <;>
      simp [h,v,d,Nat.testBit_and,Nat.testBit_or] at bal prev ⊢ <;> omega

private def holeWord (holes q : ℕ) := holes ||| (holes >>> q)
private def sameWord (c : Cube) (q holes : ℕ) :=
  let same := (c.yes &&& (c.yes >>> q)) ||| (c.no &&& (c.no >>> q))
  same ^^^ (same &&& holeWord holes q)

private theorem count_step (x n : ℕ) :
    bitCountSimple x (n+1) = bitCountSimple x n + (x.testBit n).toNat := by
  simp only [bitCountSimple,Finset.sum_range_succ]
  cases x.testBit n <;> simp

theorem terms_counts {w n len q holes y f i : ℕ} {c : Cube} (hi : i<n)
    (hy : ∀ p<len, y.testBit (w*p+i) = c.yes.testBit p)
    (hf : ∀ p<len, f.testBit (w*p+i) = c.no.testBit p) :
    let t := terms w n len q holes y f
    t.1 = bitCountSimple (holeWord holes q) (len-q) ∧
    amount i t.2 = bitCountSimple (sameWord c q holes) (len-q) ∧
    t.1 + amount i t.2 ≤ len-q := by
  let same := (y &&& (y >>> (q*w))) ||| (f &&& (f >>> (q*w)))
  let process := fun (acc : ℕ × List ℕ) (p : ℕ) =>
    if holes.testBit p || holes.testBit (p+q) then (acc.1+1,acc.2)
    else (acc.1,(col same w n p 0)::acc.2)
  suffices ∀ j ≤ len-q,
      let t := (List.range j).foldl process (0,[])
      t.1 = bitCountSimple (holeWord holes q) j ∧
      amount i t.2 = bitCountSimple (sameWord c q holes) j ∧ t.1+amount i t.2 ≤ j from
    this _ le_rfl
  intro j
  induction j with
  | zero => simp [amount,bitCountSimple]
  | succ j ih =>
    intro hj
    obtain ⟨hh,he,hle⟩ := ih (by omega)
    have edge : (col same w n j 0).testBit i =
        ((c.yes.testBit j && c.yes.testBit (j+q)) || (c.no.testBit j && c.no.testBit (j+q))) := by
      simp only [col_bit,hi,decide_true,Bool.true_and,Nat.add_zero,same,Nat.testBit_or,Nat.testBit_and,
        Nat.testBit_shiftRight]
      rw [show q*w+(w*j+i)=w*(j+q)+i by ring, hy _ (by omega), hf _ (by omega),
        hy _ (by omega), hf _ (by omega)]
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,count_step]
    generalize eqprev : (List.range j).foldl process (0,[]) = old at hh he hle ⊢
    simp only [process]
    cases h₁ : holes.testBit j <;> cases h₂ : holes.testBit (j+q) <;>
      simp [h₁,h₂,holeWord,sameWord,Nat.testBit_shiftRight,Nat.add_comm q j,amount,edge] at hh he hle ⊢ <;>
      have := Bool.toNat_le ((c.yes.testBit j && c.yes.testBit (j+q)) ||
                             (c.no.testBit j && c.no.testBit (j+q))) <;> omega

/-- The packed population count proves the original scalar score bound for every active cube. -/
theorem score_sound {joint : Bool} {w n len q holes y f u active i : ℕ} {c : Cube} (hi : i<n)
    (hy : ∀ p<len, y.testBit (w*p+i) = c.yes.testBit p)
    (hf : ∀ p<len, f.testBit (w*p+i) = c.no.testBit p)
    (ha : active.testBit i = true) (hc : Compact.score joint y f w n len q holes u active = true) :
    scoreUpper (if joint then .joint else .single) len q holes c ≤ u := by
  have one := terms_counts (q := q) (holes := holes) hi hy hf
  have two := terms_counts (q := 2*q) (holes := holes) hi hy hf
  cases joint <;> simp only [Compact.score,Bool.false_eq_true,Bool.true_eq,ite_false,ite_true,
    Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at hc ⊢
  all_goals
    obtain ⟨limit,ok⟩ := hc
    have bit := congrArg (fun z : ℕ => z.testBit i) ok
    simp only [Nat.testBit_and,ha,Bool.and_true] at bit
    have bound := scoreDigits_sound i 8 _ _ _ _ limit bit
    simp only [ha,Bool.not_true,Bool.toNat_false,Nat.add_zero,amount] at bound
    simp only [scoreUpper,gapUpper,countBits_eq]
    change _ = bitCountSimple _ _ ∧ _ = bitCountSimple _ _ ∧ _ at one two
    obtain ⟨h₁,e₁,b₁⟩ := one
    obtain ⟨h₂,e₂,b₂⟩ := two
    simp only [h₁,e₁,h₂,e₂,holeWord,sameWord] at bound b₁ b₂
    dsimp only [holeWord] at *
    omega

end Erdos197Density.Rows.ShortCover.WalkTable

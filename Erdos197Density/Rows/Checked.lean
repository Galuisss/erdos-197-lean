import Erdos197Density.Rows.Components

/-! Kernel checking of integer bounds, with their interpretation for genuine prefixes. -/

namespace Erdos197Density.Rows

open scoped BigOperators

inductive ScoreKind where
  | single
  | joint
  deriving DecidableEq

def integerScore {n : ℕ} (kind : ScoreKind) (w : Row n) (gap : ℕ) : ℕ :=
  match kind with
  | .single => score w gap
  | .joint => jointScore w gap

structure BoundEntry where
  kind : ScoreKind
  length : ℕ
  holes : ℕ
  gap : ℕ
  upper : ℕ
  deriving DecidableEq

def FastScreen {n : ℕ} (w : Row n) : Prop :=
  ∀ a d : Fin n, 0 < d.val → a.val + 3 * d.val < n →
    ¬ ((extend w a.val = some false ∧ extend w (a.val + d.val) = some true ∧
        extend w (a.val + 2 * d.val) = some true ∧ extend w (a.val + 3 * d.val) = some false) ∨
       (extend w a.val = some true ∧ extend w (a.val + d.val) = some false ∧
        extend w (a.val + 2 * d.val) = some false ∧ extend w (a.val + 3 * d.val) = some true))

set_option synthInstance.maxSize 256 in
instance {n : ℕ} (w : Row n) : Decidable (FastScreen w) := by
  unfold FastScreen
  infer_instance

theorem fastScreen_of_fourAPScreen {n : ℕ} {w : Row n} (hw : FourAPScreen w) :
    FastScreen w := by
  intro a d hdpos hbound hbad
  have ha₁ : a.val + d.val < n := by omega
  have ha₂ : a.val + 2 * d.val < n := by omega
  have hf := hw a ⟨a.val + d.val, ha₁⟩ ⟨a.val + 2 * d.val, ha₂⟩
    ⟨a.val + 3 * d.val, hbound⟩
    (by change a.val < a.val + d.val; omega) (by change a.val + (a.val + 2*d.val) = 2*(a.val+d.val); omega)
    (by change a.val+d.val+(a.val+3*d.val) = 2*(a.val+2*d.val); omega)
  apply hf
  simpa [extend, a.isLt, ha₁, ha₂, hbound] using hbad

def BoundEntry.Valid (entry : BoundEntry) : Prop :=
  ∀ w : Row entry.length, holeCount w = entry.holes → FastScreen w →
    integerScore entry.kind w entry.gap ≤ entry.upper

instance (entry : BoundEntry) : Decidable entry.Valid := by
  unfold BoundEntry.Valid
  infer_instance

def BoundEntry.check (entry : BoundEntry) : Bool := decide entry.Valid

theorem BoundEntry.check_sound {entry : BoundEntry} (h : entry.check = true) : entry.Valid :=
  of_decide_eq_true h

def checkTable (table : List BoundEntry) : Bool := table.all BoundEntry.check

theorem checkedTable_sound {table : List BoundEntry} (hchecked : checkTable table = true)
    {entry : BoundEntry} (hentry : entry ∈ table) : entry.Valid := by
  apply BoundEntry.check_sound
  exact List.all_eq_true.mp hchecked entry hentry

/-- The length-four entries of the supplied fair single and joint tables. -/
def fourRowTable : List BoundEntry :=
  [⟨.single, 4, 0, 1, 6⟩, ⟨.single, 4, 1, 1, 5⟩,
   ⟨.single, 4, 2, 1, 4⟩, ⟨.single, 4, 3, 1, 3⟩,
   ⟨.single, 4, 4, 1, 3⟩,
   ⟨.joint, 4, 0, 1, 20⟩, ⟨.joint, 4, 1, 1, 20⟩,
   ⟨.joint, 4, 2, 1, 18⟩, ⟨.joint, 4, 3, 1, 14⟩,
   ⟨.joint, 4, 4, 1, 14⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fourRowTable_checked : checkTable fourRowTable = true := by decide

/-- Every checked table entry applies to an arithmetic row of a realizing rank. -/
theorem actual_row_checked_bound {table : List BoundEntry} (hchecked : checkTable table = true)
    {entry : BoundEntry} (hentry : entry ∈ table)
    {S : Set ℕ} {rank : ℕ → ℕ} (ha : Admissible S rank)
    (cut base step : ℕ) (hstep : 0 < step)
    (hholes : holeCount (ofRank S rank cut base step entry.length) = entry.holes) :
    integerScore entry.kind (ofRank S rank cut base step entry.length) entry.gap ≤ entry.upper :=
  checkedTable_sound hchecked hentry _ hholes
    (fastScreen_of_fourAPScreen (ofRank_screen ha cut base step entry.length hstep))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem five_row_joint_integer_price :
    ∀ w : Row 5, FastScreen w → 2 * jointScore w 1 ≤ 48 + 8 * holeCount w := by
  decide

/-- The joint price with quarter-unit intercept `48` and hole price `8`. -/
theorem five_row_joint_price (w : Row 5) (hw : FourAPScreen w) :
    2 * (𝔼 f : Fin 5 → Bool,
      ((disagreements (fill w f) 1 : ℚ) + 2 * disagreements (fill w f) 2)) ≤
      (48 + 8 * (holeCount w : ℚ)) / 4 := by
  have hs : 2 * (jointScore w 1 : ℚ) ≤ 48 + 8 * (holeCount w : ℚ) := by
    exact_mod_cast five_row_joint_integer_price w (fastScreen_of_fourAPScreen hw)
  rw [jointScore_eq_four_expectation w 1 (by decide)] at hs
  norm_num at hs ⊢
  linarith

theorem actual_five_row_joint_price {S : Set ℕ} {rank : ℕ → ℕ}
    (ha : Admissible S rank) (cut base step : ℕ) (hstep : 0 < step) :
    let w := ofRank S rank cut base step 5
    2 * (𝔼 f : Fin 5 → Bool,
      ((disagreements (fill w f) 1 : ℚ) + 2 * disagreements (fill w f) 2)) ≤
      (48 + 8 * (holeCount w : ℚ)) / 4 := by
  exact five_row_joint_price _ (ofRank_screen ha cut base step 5 hstep)

end Erdos197Density.Rows

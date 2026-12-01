module
public import Erdos197Density.Rows.ShortCoverWalk.Tables
public meta import Lean.Elab.Tactic

/-! Assemble the exported certificates by branching on the next bit of the hole mask.
The two accumulated masks use opposite bit orders. A family records its witnesses once for all scores. -/

@[expose] public section
namespace Walk

inductive Available (len mask : Nat) (goals : List (Bool × Nat × Nat)) : Bool → Prop
  | direct (allow : Bool) (cert : Accepted len mask goals false) : Available len mask goals allow
  | after (cert : Accepted len mask goals true) : Available len mask goals true

inductive MaskBatch (len : Nat) (goals : List (Bool × Nat × Nat)) (allow : Bool) :
    Nat → Nat → Nat → Nat → Nat → Prop
  | leaf (n lo rev stride : Nat) (cert : Available len (min lo rev) goals allow) :
    MaskBatch len goals allow n 0 lo rev stride
  | empty (h lo rev stride : Nat) : MaskBatch len goals allow 0 (h+1) lo rev stride
  | fork (n h lo rev stride : Nat)
      (zero : MaskBatch len goals allow n (h+1) lo rev (2*stride))
      (one : MaskBatch len goals allow n h (lo+stride) (rev+2^n) (2*stride)) :
    MaskBatch len goals allow (n+1) (h+1) lo rev stride

end Walk

public meta section
open Lean Elab Tactic Meta

/-- Emit constructor applications directly; the kernel checks every referenced certificate
and the indices of both children at every fork. -/
elab "pack_masks " stem:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let args := target.getAppArgs
  unless target.isAppOfArity ``Walk.MaskBatch 8 do throwError "expected a Walk.MaskBatch"
  let #[len, goals, allow, n, h, lo, rev, stride] := args | throwError "invalid batch parameters"
  let env ← getEnv
  let ns ← getCurrNamespace
  let base := stem.getId.toString
  let batch := #[len,goals,allow]
  let rec build (n h lo rev stride : Nat) : Except String Expr := do
    let params := #[mkNatLit lo,mkNatLit rev,mkNatLit stride]
    match n, h with
    | rem, 0 =>
      let m := min lo rev
      let name := ns ++ Name.mkSimple (base ++ "Mask" ++ String.ofList (Nat.toDigits 16 m)) ++ `certificate
      let some ci := env.find? name | throw s!"missing mask certificate {name}"
      let proof := mkConst name
      let cert := if ci.type.appArg!.isConstOf ``Bool.true then
          mkAppN (mkConst ``Walk.Available.after) #[len,mkNatLit m,goals,proof]
        else mkAppN (mkConst ``Walk.Available.direct) #[len,mkNatLit m,goals,allow,proof]
      return mkAppN (mkConst ``Walk.MaskBatch.leaf) (batch ++ #[mkNatLit rem] ++ params ++ #[cert])
    | 0, k+1 =>
      return mkAppN (mkConst ``Walk.MaskBatch.empty) (batch ++ #[mkNatLit k] ++ params)
    | d+1, k+1 =>
      let left ← build d (k+1) lo rev (2*stride)
      let right ← build d k (lo+stride) (rev+2^d) (2*stride)
      return mkAppN (mkConst ``Walk.MaskBatch.fork) (batch ++ #[mkNatLit d,mkNatLit k] ++ params ++ #[left,right])
  let result := build (← getNatValue? n).get! (← getNatValue? h).get!
    (← getNatValue? lo).get! (← getNatValue? rev).get! (← getNatValue? stride).get!
  match result with
  | .error message => throwError message
  | .ok proof => goal.assign proof; replaceMainGoal []

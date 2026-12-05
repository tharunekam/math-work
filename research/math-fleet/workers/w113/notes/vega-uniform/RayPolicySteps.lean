prelude
import RayPolicyKernel

namespace VegaRayPolicies
noncomputable section

private def splitValue (skip a b : Bool) : Bool :=
  match skip with
  | true => a
  | false => VegaC00Primitive.both a b

private theorem combine {a b : Bool} (ha : Eq a true) (hb : Eq b true) :
    Eq (VegaC00Primitive.both a b) true :=
  Eq.trans (congrArg (fun x => VegaC00Primitive.both x b) ha) hb

/-- A symbolic pivot step compares the decision bit without evaluating the descendants. -/
theorem checked_skip (p i m : Nat) (s : Counts)
    (flag : Eq (Nat.beq i p) true) (lower : Eq (walk p i m s) true) :
    Eq (walk p (Nat.succ i) m s) true :=
  Eq.trans (congrArg (fun f => splitValue f (walk p i m s)
    (walk p i (m+Nat.pow 2 i) (insert s p i m))) flag) lower

/-- One explicit mask and one explicit next state suffice to join two original subtrees. -/
theorem checked_take_or_skip (p i m next : Nat) (s child : Counts)
    (flag : Eq (Nat.beq i p) false) (mask_eq : Eq (m+Nat.pow 2 i) next)
    (state_eq : Eq (insert s p i m) child)
    (left : Eq (walk p i m s) true) (right : Eq (walk p i next child) true) :
    Eq (walk p (Nat.succ i) m s) true :=
  let right0 : Eq (walk p i (m+Nat.pow 2 i) (insert s p i m)) true :=
    Eq.trans (congrArg (fun n => walk p i n (insert s p i m)) mask_eq)
      (Eq.trans (congrArg (fun z => walk p i next z) state_eq) right)
  Eq.trans (congrArg (fun f => splitValue f (walk p i m s)
    (walk p i (m+Nat.pow 2 i) (insert s p i m))) flag)
    (@combine (walk p i m s) (walk p i (m+Nat.pow 2 i) (insert s p i m)) left right0)

end
end VegaRayPolicies
#print axioms VegaRayPolicies.checked_skip
#print axioms VegaRayPolicies.checked_take_or_skip

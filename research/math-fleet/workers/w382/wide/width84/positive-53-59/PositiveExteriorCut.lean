import ExteriorPartition

namespace Erdos142Interval90.PositiveExteriorCut
open Erdos142Interval90.ExteriorPartition (Excluded split_site close)
open Erdos142Interval90.ExteriorSearch Erdos142Interval90.BitPropagation

inductive Cut where
  | leaf (start : Nat)
  | fork (site : Nat) (omitted selected : Cut)

def check (l r : Nat) : Cut → Nat → Nat → Bool
  | .leaf start, required, absent =>
    decide (start ≤ 84) &&
      reject FourTermInterval.MaskCapacity.Table20.cap l r (List.range' start (84-start))
        required (erase (erase (2^90-1) absent) (forbidden required steps))
  | .fork j omitted selected, required, absent =>
    decide (j < 90) && (check l r omitted required (absent ||| 2^j) &&
      check l r selected (required ||| 2^j) absent)

/-- A successful decision tree excludes the original population pair for all physical boards. -/
theorem sound {l r : Nat} (tree : Cut) {required absent : Nat}
    (checked : check l r tree required absent = true) : Excluded l r required absent := by
  induction tree generalizing required absent with
  | leaf start =>
    obtain ⟨fits,rejected⟩ := Bool.and_eq_true.mp checked
    exact close (start := start) (of_decide_eq_true fits) rejected
  | fork j omitted selected omittedSound selectedSound =>
    obtain ⟨fits,children⟩ := Bool.and_eq_true.mp checked
    obtain ⟨left,right⟩ := Bool.and_eq_true.mp children
    exact split_site (j := j) (of_decide_eq_true fits) (omittedSound left) (selectedSound right)

end Erdos142Interval90.PositiveExteriorCut

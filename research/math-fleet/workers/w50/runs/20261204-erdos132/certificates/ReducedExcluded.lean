module
public import CoverageCatalogue
public section
namespace Erdos132.Coverage.ReducedExcluded
open Erdos132.Coverage.Catalogue

@[expose] def selectedSix (n : Nat) : Bool :=
  match n with
  | 556 => true
  | 579 => true
  | 582 => true
  | 758 => true
  | 787 => true
  | 888 => true
  | 964 => true
  | 1023 => true
  | 1149 => true
  | 1273 => true
  | 1840 => true
  | 1860 => true
  | 2219 => true
  | 2736 => true
  | 2956 => true
  | 3270 => true
  | 3994 => true
  | 4055 => true
  | 4753 => true
  | 5235 => true
  | 5320 => true
  | _ => false

@[expose] def excluded (i : Id) : Bool :=
  !(kept i) && ((sites i == 4) || (sites i == 5) || (sites i == 7) ||
    ((sites i == 6) && selectedSix i.val))

theorem excluded_is_forbidden (i : Id) (h : excluded i = true) : kept i = false := by
  have hh := (Bool.and_eq_true_iff.mp h).1
  cases hkept : kept i <;> simp_all

end Erdos132.Coverage.ReducedExcluded
#print axioms Erdos132.Coverage.ReducedExcluded.excluded_is_forbidden

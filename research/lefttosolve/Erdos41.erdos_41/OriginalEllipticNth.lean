module
prelude
public import OriginalEllipticLabels
public import Mathlib.Data.Nat.Nth

@[expose] public section
namespace Erdos41.OriginalEllipticLabels

/-- For the canonical enumeration of every infinite upstream B₃ set,
the rank price 1544247915653983 / 10^15 is exceeded cofinally. -/
theorem cofinal_nth (A : Set Nat) (B : NtupleCondition A 3) (infinite : A.Infinite) (n : Nat) :
    ∃ j, n < j ∧ SecondAngularData.p * (j + 1)^3 < SecondAngularData.q * Nat.nth (· ∈ A) j :=
  cofinal A B (Nat.nth (· ∈ A)) (fun _ _ eq => Nat.nth_injective infinite eq)
    (Nat.nth_mem_of_infinite infinite) n

end Erdos41.OriginalEllipticLabels
#print axioms Erdos41.OriginalEllipticLabels.cofinal_nth

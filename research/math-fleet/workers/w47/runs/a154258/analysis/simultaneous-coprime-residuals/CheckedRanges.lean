module

prelude
public import CoreResidueCover
public import Init.Data.Array.Basic
public import Init.Data.List.Nat.Range
import Init.RCases

@[expose] public section

set_option autoImplicit false

namespace A154258.ResidueCertificate

/-- Every index in the half-open interval satisfies the predicate. -/
def CheckedRange (p : Nat → Prop) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → p i

theorem CheckedRange.merge {p : Nat → Prop} {lo mid hi : Nat}
    (left : CheckedRange p lo mid) (right : CheckedRange p mid hi) : CheckedRange p lo hi := by
  intro i lower upper
  rcases Classical.em (i < mid) with h | h
  · exact left i lower h
  · exact right i (by omega) upper

theorem checkedRange_of_all (f : Nat → Bool) (lo count : Nat)
    (cert : (List.range count).all (fun i => f (lo + i)) = true) :
    CheckedRange (fun i => f i = true) lo (lo + count) := by
  intro i lower upper
  have member : i - lo ∈ List.range count := List.mem_range.mpr (by omega)
  have yes := List.all_eq_true.mp cert (i - lo) member
  have index : lo + (i - lo) = i := by omega
  simpa only [index] using yes

end A154258.ResidueCertificate

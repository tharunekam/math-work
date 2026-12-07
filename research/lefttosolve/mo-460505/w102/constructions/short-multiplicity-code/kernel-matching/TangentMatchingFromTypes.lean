import TangentMatchingTypes
import TangentMatchingSum

namespace TangentMatchingSplit

/-- A list of numerical plane types satisfying the aggregate incidence and matching
identities obeys the bound. The local per-plane dual inequality follows from the type
data and its range in this theorem. -/
theorem square_sum_bound_from_types {P : Type} (planes : List P) (s : Int)
    (tripled : P → Bool) (tangent degree : P → Nat) (weights : P → List Nat)
    (count : planes.length = 72)
    (types : ∀ p ∈ planes, IncidenceType (tripled p) (tangent p))
    (degree_ok : ∀ p ∈ planes, degree p < 20)
    (sorted : ∀ p ∈ planes, SortedWeights 1 (weights p))
    (lengths : ∀ p ∈ planes, (weights p).length = if tripled p then 1 else tangent p)
    (lower : ∀ p ∈ planes, (weights p).sum + (4 - (weights p).length) ≤ 19+tangent p-degree p)
    (upper : ∀ p ∈ planes, 19+tangent p-degree p ≤ (weights p).sum + 9*(4 - (weights p).length))
    (incidence : TangentMatchingSum.total
        (fun p => ((19+tangent p-degree p : Nat) : Int)) planes = 3*s)
    (component : TangentMatchingSum.total
        (fun p => ((if tangent p == 4 then 564 else 0) - (if tangent p == 1 then 141 else 0))
          - 60 * (degree p : Int)) planes ≤ 0)
    (matching : TangentMatchingSum.total
        (fun p => ((weights p).map (fun a => value (tripled p) a (degree p))).sum) planes ≤ 0) :
    s ≤ 492 := by
  apply TangentMatchingSum.all_plane_bound planes _ _ _ count s incidence component matching
  intro p hp
  have h := pointwise_component_bound (types p hp) (degree_ok p hp) (sorted p hp)
    (lengths p hp) (lower p hp) (upper p hp)
  simpa only [Int.add_sub_assoc] using h

end TangentMatchingSplit

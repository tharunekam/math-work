prelude
import Level18W154Transfer
import Extended53RoutePrimeDomain
import Extended53CanonicalDivisors

/-! Transfer the two W154 path theorems to the exact published list of 263 multipliers. -/
namespace Level18W154Finite

/-- Apply the two path implications using the checked primality of every route vertex. -/
theorem exclusions {F : Level18W154Transfer.PathTest} {E : Nat → Prop} {e : Nat}
    (eqs : Level18W154Transfer.PathEquations F) (laws : Level18W154Transfer.Implications F E e)
    (eligible : ∀ p, Extended53RoutePrimeSupport.Ordinary p → E p) :
    ∀ d ∈ Extended53CanonicalDivisors.forbidden, e % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  rw [Extended53CanonicalDivisors.forbidden_eq] at hd
  obtain ⟨⟨a,q⟩, entry, rfl⟩ := List.mem_map.mp hd
  exact Level18W154Transfer.exclusions eqs laws
    (fun w hw p hp => eligible p (Extended53RoutePrimeDomain.ordinary w hw p hp)) entry

end Level18W154Finite

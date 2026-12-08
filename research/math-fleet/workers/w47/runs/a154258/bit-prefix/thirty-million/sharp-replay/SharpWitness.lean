module

public import Checked17504001
public import TranslatedCore
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover
theorem attained_prime_17385773 : ∀ a b : Nat, a*b=17385773 → a=1 ∨ b=1 := by
  exact unit_factors (origin := 17307552) (j := 78221) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) B17504001.prime_bits (by decide +kernel)

theorem attained_17582216 : CoreBounded 196443 17582216 := by
  refine ⟨17385773,27,5,by decide +kernel,attained_prime_17385773,?_⟩
  decide +kernel

#print axioms attained_prime_17385773
#print axioms attained_17582216
end A154258.SegmentedPrimeCover

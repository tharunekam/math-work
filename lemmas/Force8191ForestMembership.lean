module
prelude
public import Force8191Dyadic
public import Force8191WheelForest
public import Force8191Reduced
import Init.Classical
import Init.Omega

public section
namespace Force8191ForestMembership
open Force8191Euler

/-- The exact ordinary-prime balance and supplier hypotheses already force 8191
into the residual support. No lower bound on the binary exponent is an input. -/
theorem forced {a e : Nat} (he : 4 ≤ e) (V : List Nat) (nd : V.Nodup)
    (large : ∀ p ∈ V, 5641 < p) (odd : V.prod % 2 = 1)
    (prime : ∀ p ∈ V, ∀ d, 1 < d → d < p → p % d ≠ 0)
    (unique : ∀ q ∈ V, ∀ p ∈ V, ∀ r ∈ V, q ∣ p+1 → q ∣ r+1 → p = r)
    (edge : ∀ p ∈ V, ∀ q ∈ V, q ∣ p+1 → 2*q ≤ p+1)
    (represent : ∀ p ∈ V, (∀ q ∈ V, ¬ q ∣ p+1) →
       ∃ b c C : Nat, 1 ≤ b ∧ C ∈ Force8191WheelForest.caps ∧ p+1 = 2^b*41^c*C)
    (balance : (2^a+1)*(41^e+1)*eulerNum core*eulerNum V =
      2*2^a*41^e*core.prod*V.prod) : 8191 ∈ V := by
  apply Classical.byContradiction
  intro absent
  have mass := Force8191WheelForest.mass_bound V nd large absent prime unique edge represent
  have h := Force8191Reduced.residual V mass (fun p hp => by have := large p hp; omega)
  exact Force8191Dyadic.excludes_small_mass he V odd h balance

end Force8191ForestMembership

import Mathlib

namespace MathFleet.W104.CarryComb

-- Elementary local steps for the ordinary carry-tree argument.
theorem deepest_leaf_count {l : ℕ} (h0 : 0 < l) (h2 : l ≤ 2) (he : Even l) : l = 2 := by
  obtain ⟨k, hk⟩ := he
  omega

theorem predecessor_leaf_count {l : ℕ} (h2 : l ≤ 2) (he : Even (l + 1)) : l = 1 := by
  obtain ⟨k, hk⟩ := he
  omega

theorem degree120_divisor :
    (2^24-1) / Nat.gcd (1267651809154049015026365235200 : ℕ) (2^24-1) = 241 := by
  decide

theorem degree240_divisor :
    (2^40-1) / Nat.gcd (431464458966078793527225740263286614150369888680681255776924624486400 : ℕ)
      (2^40-1) = 61681 := by
  decide

#print axioms deepest_leaf_count
#print axioms predecessor_leaf_count
#print axioms degree120_divisor
#print axioms degree240_divisor

end MathFleet.W104.CarryComb

import ResidualCofactor

/-! Exact residual-order exclusions for all cofactor classes through 5000
that survive the level-18 successor sieve and are one modulo four. -/

namespace SeedSieveGcd53E6

set_option exponentiation.threshold 1600000

/-- The positive integers through 5000 that are one modulo four and have only
permitted ordinary prime factors, each to the first power. -/
def candidates : List Nat :=
  [1, 13, 61, 181, 217, 421, 433, 721, 793, 853, 889, 1453, 1477, 1561, 1777,
    2353, 2677, 2821, 2953, 3121, 3193, 3301, 3409, 3937]

/-- The gcd test is the same as `ResidualTable.excludes`. -/
theorem gcd_certificates : candidates.all
    (fun c => Nat.gcd (53^786432+1) ((2*c)^1572864-1) == 1) = true := by
  decide +kernel

/-- A divisor of the level-18 seed cannot have a cofactor in this list. -/
theorem no_survivor {q c s : Nat} (large : 1 < q) (divisor : q ∣ 53^786432+1)
    (form : q+1 = 2*c*53^s) (listed : c ∈ candidates) : False := by
  have one := beq_iff_eq.mp ((List.all_eq_true.mp gcd_certificates) c listed)
  exact ResidualCofactor.excluded_by_gcd large divisor one form

#print axioms gcd_certificates
#print axioms no_survivor

end SeedSieveGcd53E6

import Support53791Numerical
import Support53791RuleProof

namespace Erdos1052.Support53791.Instance

/-- The concrete finite catalogue proves the rule implication used by the physical bridge. -/
theorem physical_numerical {actual : Nat} (w : PhysicalConditions actual) :
    ((smallPrimes primes actual) ++ w.tail).filter (· ≤ 10^9) ∈ physicalPatterns :=
  physical_numerical_of_rules w supplierRules

end Erdos1052.Support53791.Instance

import Support53791Classification
import Support53791Physical

open Erdos1052.Support53791
open Erdos1052.Support53791.Instance

#check @physical_numerical
#check @numerical_classification
#check @nine_forced

example {actual : Nat} (covered : Sub actual (2^primes.length - 1))
    (supplier : SupplierLaws supplierData actual) (euler : PhysicalEuler primes actual) :
    smallPrimes primes (actual &&& low) ∈ physicalPatterns :=
  numerical_classification covered supplier euler

example {actual : Nat} (w : PhysicalConditions actual) :
    ((smallPrimes primes actual) ++ w.tail).filter (· ≤ 10^9) ∈ physicalPatterns :=
  physical_numerical w

example : physicalPatterns.length = 9 := by decide +kernel
example : forcedValues = [107581,131071,166783,215161,262111,524287,1048573,4194271,10747903] := rfl

#print axioms Erdos1052.Support53791.projection
#print axioms physical_numerical_of_rules
#print axioms physical_numerical
#print axioms numerical_classification
#print axioms classification
#print axioms nine_forced

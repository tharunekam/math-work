import PrimePrefixCompletion

namespace WilsonCRT
open Finset

/-- The completion product also covers a prefix that already contains at
least k prime factors. Its remaining required cardinality is then zero. -/
theorem prime_intersection_completion_all {N k lo hi : ℕ}
    (positive : 0<N) (many : k≤N.primeFactors.card) (order : lo≤hi)
    (card : (primesThrough hi\primesThrough lo).card =
      k-(N.primeFactors∩primesThrough lo).card) :
    (∏p∈N.primeFactors∩primesThrough lo,p)*
      (∏p∈primesThrough hi\primesThrough lo,p)≤N := by
  by_cases within : (N.primeFactors∩primesThrough lo).card≤k
  · apply prime_intersection_completion positive many order
    omega
  · have size : (primesThrough hi\primesThrough lo).card=0 := by omega
    have empty : primesThrough hi\primesThrough lo=∅ := Finset.card_eq_zero.mp size
    rw [empty,Finset.prod_empty,mul_one]
    exact Nat.le_of_dvd positive
      ((Finset.prod_dvd_prod_of_subset (N.primeFactors∩primesThrough lo)
        N.primeFactors id Finset.inter_subset_left).trans N.prod_primeFactors_dvd)

#print axioms prime_intersection_completion_all
end WilsonCRT

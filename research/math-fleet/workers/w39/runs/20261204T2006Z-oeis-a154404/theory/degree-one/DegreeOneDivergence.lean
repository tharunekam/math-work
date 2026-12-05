import EulerProduct
import DegreeOneBounds

open scoped NumberField
namespace W39.DegreeOne

/-- In every number field, rational primes admitting a prime ideal of residue
degree one have a divergent sum of reciprocals, counted once per rational prime. -/
theorem degree_one_prime_reciprocals_diverge (K : Type*) [Field K] [NumberField K] :
    ¬ Summable (fun p : {p : Nat.Primes // HasDegreeOne K p} => 1/(p.val : ℝ)) := by
  intro h
  obtain ⟨C,hC⟩ := euler_products_bounded K (ideal_reciprocals_summable_of_degree_one K h)
  apply dedekindZeta_not_bounded K
  refine ⟨C, fun s hs => ?_⟩
  rw [Chebotarev.dedekindZeta_eq_tprod_primeIdeal K (show 1 < (s : ℂ).re by simpa using hs)]
  exact hC s hs

end W39.DegreeOne
#print axioms W39.DegreeOne.degree_one_prime_reciprocals_diverge

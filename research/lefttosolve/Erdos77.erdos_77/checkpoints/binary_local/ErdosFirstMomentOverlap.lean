import ErdosFirstMomentEndpoint

namespace Erdos77FirstMoment

open Filter Erdos77Bounds
open scoped Topology

/-- The two displayed normalizations in the neighboring Ramsey questions
agree at every index, including zero with the library's real division. -/
theorem prefactor_eq_rpow (k : ℕ) :
    ramseyPrefactor k=(SimpleGraph.diagonalRamsey k:ℝ)/((k:ℝ)*(2:ℝ)^((k:ℝ)/2)) := by
  have expo : (2:ℝ)^((k:ℝ)/2)=(Real.sqrt 2)^k := calc
    _ = (2:ℝ)^((1/2:ℝ)*(k:ℝ)) := congrArg (fun z : ℝ => (2:ℝ)^z) (by ring)
    _ = ((2:ℝ)^(1/2:ℝ))^(k:ℝ) := Real.rpow_mul (by norm_num) _ _
    _ = _ := by rw [←Real.sqrt_eq_rpow,Real.rpow_natCast]
  exact congrArg (fun a : ℝ => (SimpleGraph.diagonalRamsey k:ℝ)/((k:ℝ)*a)) expo.symm

/-- Any improvement over sqrt(2) in the lower endpoint of Erdős 77 implies
the full divergence proposition asked in Erdős 1029. No theorem asserting
either open conjecture is imported. -/
theorem strict_endpoint_implies_prefactor_statement
    (gap : Real.sqrt 2<liminf normalizedRamseyRoot atTop) :
    Tendsto (fun k : ℕ => (SimpleGraph.diagonalRamsey k:ℝ)/
      ((k:ℝ)*(2:ℝ)^((k:ℝ)/2))) atTop atTop := by
  have eqn : (fun k : ℕ => (SimpleGraph.diagonalRamsey k:ℝ)/((k:ℝ)*(2:ℝ)^((k:ℝ)/2)))=ramseyPrefactor :=
    funext (fun k => (prefactor_eq_rpow k).symm)
  rw [eqn]
  exact prefactor_diverges_of_strict_endpoint gap

/-- Failure of that divergence proposition pins the lower, but not upper,
cluster endpoint of the actual diagonal Ramsey sequence. -/
theorem endpoint_if_prefactor_statement_fails
    (fails : ¬Tendsto (fun k : ℕ => (SimpleGraph.diagonalRamsey k:ℝ)/
      ((k:ℝ)*(2:ℝ)^((k:ℝ)/2))) atTop atTop) :
    liminf normalizedRamseyRoot atTop=Real.sqrt 2 := by
  apply le_antisymm _ sqrt_two_le_ramsey_liminf
  by_contra! gap
  exact fails (strict_endpoint_implies_prefactor_statement gap)

end Erdos77FirstMoment

#print axioms Erdos77FirstMoment.prefactor_eq_rpow
#print axioms Erdos77FirstMoment.strict_endpoint_implies_prefactor_statement
#print axioms Erdos77FirstMoment.endpoint_if_prefactor_statement_fails

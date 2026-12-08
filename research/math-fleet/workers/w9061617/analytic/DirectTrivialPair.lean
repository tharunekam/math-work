import Expdb.ExponentialSums.ExponentPairs

/-!
The trivial exponent pair follows straight from the count of unit-norm summands.
This replacement avoids the exponent-sum growth characterization used by the
general provider proof. The two nontrivial A/B transformations are separate.
-/

namespace Expdb
open Filter

theorem direct_zero_one_pair : IsExponentPair 0 1 := by
  refine ⟨by norm_num, ?_⟩
  intro N T F a b hN _ _ hab φ _
  refine ⟨id, strictMono_id, VariableObject.fixed 0, VariableObject.fixed 1,
    IsEqUpToInfinitesimal.refl _, IsEqUpToInfinitesimal.refl _, ?_⟩
  apply Asymptotics.IsBigO.of_bound 3
  filter_upwards [] with i
  have hnonneg : 0 ≤ N (φ i) := zero_le_one.trans (hN _)
  simpa only [id_eq, VariableObject.fixed, Real.rpow_zero, Real.rpow_one, one_mul,
    Real.norm_eq_abs, abs_of_nonneg hnonneg] using
    norm_exponentialSum_le_three_mul F T N a b hN hab (φ i)

#print axioms direct_zero_one_pair
end Expdb

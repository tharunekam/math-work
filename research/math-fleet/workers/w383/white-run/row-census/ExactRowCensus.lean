import ExactOrbit
import CensusAgreement

namespace Rule30
theorem single_seed_row_population_lower (a s : Nat)
    (age : (s*(2*(2^s+1))+4)*(4*2^s)≤a) :
    s≤Rule30WhitePopulation.population state a := by
  rw [←Rule30RowCensus.weight_eq_population]
  exact Rule30RowCensus.row_weight_lower state (fun _=>rfl) (fun _ _=>rfl) a s age
end Rule30
#print axioms Rule30.single_seed_row_population_lower

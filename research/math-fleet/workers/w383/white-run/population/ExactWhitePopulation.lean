import ExactOrbit
import WhitePopulation

namespace Rule30
theorem centerColumn_white_run_start_population (a n : Nat)
    (run : ∀k<n, centerColumn (a+k)=false) :
    17*n+4*Rule30WhitePopulation.population state a≤17*a+48 :=
  Rule30WhitePopulation.white_run_population state (fun _ _=>rfl) (fun _=>rfl) a n run
end Rule30
#print axioms Rule30.centerColumn_white_run_start_population

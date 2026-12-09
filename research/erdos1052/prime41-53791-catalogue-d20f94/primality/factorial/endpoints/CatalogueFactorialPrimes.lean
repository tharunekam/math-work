import CatalogueFactorialValue
import CatalogueFactorialReduction

namespace Erdos1052.Catalogue53791.Factorial

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem all_305_noProperDivisor : ∀ p ∈ Erdos1052.Catalogue53791.candidates,
    Erdos1052.Support53791.Catalogue.NoProperDivisor p :=
  candidates_noProperDivisor_of_one_residue factorial_residue

#print axioms all_305_noProperDivisor

end Erdos1052.Catalogue53791.Factorial

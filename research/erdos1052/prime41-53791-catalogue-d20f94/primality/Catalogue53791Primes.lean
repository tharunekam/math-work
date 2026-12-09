import Repeated41TailPrattRegistered
import Catalogue53791Pratt

namespace Erdos1052.Catalogue53791

theorem candidates_noProperDivisor :
    ∀ p ∈ candidates, Erdos1052.Support53791.Catalogue.NoProperDivisor p :=
  Primality.candidates_noProperDivisor_of_lucas Repeated41TailPrattRegistered.stock_lucas

#print axioms candidates_noProperDivisor

end Erdos1052.Catalogue53791

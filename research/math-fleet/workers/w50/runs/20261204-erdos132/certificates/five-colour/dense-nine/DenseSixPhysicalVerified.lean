import DenseSixPhysical
import DenseAllSixVerified

namespace Erdos132.DenseSixPhysical
open Erdos132.DenseProjection Erdos132.PatternRestriction

theorem recognizes (d : Colouring 6 4) (realized : Realizable d) :
    AllSix.recognizes (encoded (digits d))=true :=
  recognizes_of_roots AllSix.all_roots d realized

end Erdos132.DenseSixPhysical
#print axioms Erdos132.DenseSixPhysical.recognizes

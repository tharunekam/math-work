import F6OriginalModel
import F6Shared14
import F6Shared15
import F6Shared28

namespace Green17Bridge.FrontierSix

open Green17FastPropagation.F6.Shared

theorem historical6_rFTTTT_from_fourteen (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f F6Shared14.guard) : False :=
  F6Shared14.closed f (original_model f hs) hg

theorem historical6_rTTTTT_from_fifteen (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f F6Shared15.guard) : False :=
  F6Shared15.closed f (original_model f hs) hg

theorem historical6_full_rTTTFT (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f F6Shared28.guard) : False :=
  F6Shared28.closed f (original_model f hs) hg

#print axioms historical6_rFTTTT_from_fourteen
#print axioms historical6_rTTTTT_from_fifteen
#print axioms historical6_full_rTTTFT

end Green17Bridge.FrontierSix


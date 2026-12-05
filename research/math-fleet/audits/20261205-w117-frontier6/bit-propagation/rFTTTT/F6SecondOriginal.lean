import F6CanonicalAdapter
import F6FTTTT

namespace Green17Bridge.FrontierSix

theorem direct_rFTTTT_from_nineteen (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f Green17FastPropagation.F6.rFTTTT.guard) : False :=
  Green17FastPropagation.F6.rFTTTT.closed f (original_model f hs) hg

#print axioms direct_rFTTTT_from_nineteen
end Green17Bridge.FrontierSix

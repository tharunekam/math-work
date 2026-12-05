import F6OriginalModel
import F6Strength16
import F6Strength15

namespace Green17Bridge.FrontierSix

theorem direct_rTTTTT_from_16 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f Green17FastPropagation.F6.Hinted.F6Strength16.guard) : False :=
  Green17FastPropagation.F6.Hinted.F6Strength16.closed_root f (original_model f hs) hg

#print axioms direct_rTTTTT_from_16

theorem direct_rFTTTT_from_15 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f Green17FastPropagation.F6.Hinted.F6Strength15.guard) : False :=
  Green17FastPropagation.F6.Hinted.F6Strength15.closed_root f (original_model f hs) hg

#print axioms direct_rFTTTT_from_15
end Green17Bridge.FrontierSix

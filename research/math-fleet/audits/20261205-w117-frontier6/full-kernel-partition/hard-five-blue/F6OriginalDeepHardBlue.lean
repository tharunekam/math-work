import F6OriginalModel
import F6DeepHardBlue
namespace Green17Bridge.FrontierSix
open Green17FastPropagation.F6.Hinted.DeepHardBlue

theorem deepHardBlue1 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f deepBlue1Guard) : False :=
  deepBlue1 f (original_model f hs) hg

#print axioms deepHardBlue1

theorem deepHardBlue2 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f deepBlue2Guard) : False :=
  deepBlue2 f (original_model f hs) hg

#print axioms deepHardBlue2

theorem deepHardBlue3 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f deepBlue3Guard) : False :=
  deepBlue3 f (original_model f hs) hg

#print axioms deepHardBlue3

end Green17Bridge.FrontierSix


import F6Closed
import Frontier6Generalization

namespace Green17Bridge.FrontierSix.Reduced

theorem historical6_rTTTTT_excluded_from_seventeen (f : Nat → Bool)
    (hs : counterexampleCNF.eval f = true) (hg : MatchesCube f childGuard) : False :=
  DPLL.historical6_rTTTTT_excluded f hs (child_guard_implies_original f hs hg)

#print axioms historical6_rTTTTT_excluded_from_seventeen

end Green17Bridge.FrontierSix.Reduced

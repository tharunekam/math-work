import RootSplit
import InfiniteMiddle

namespace MO121687.Full

/-- Exact registered root with only the two finite-width residual families. -/
theorem root_two_obligations (ends : ThreeEndpoints) (finite : FiniteMiddleGrids) :
    OMA.R_mo_121687_R1.RootStatement := by
  apply root_from_remaining four_endpoint
  · intro n hn hn'
    by_cases h : n=4
    · subst n; exact endpoint_three_four
    · exact ends n (by omega) hn'
  · intro e g n s hn he hcut hg hg' hs hq hd
    by_cases hfinite : n≤228
    · by_cases hmod : 15≤g ∧ 40≤n ∧ (n+2)*g^(2*g)≤8*n*(g-1)^(2*g)
      · exact moderate_qZero_nat e g n s he hmod.1 hmod.2.1 hmod.2.2 hs hq
      · exact finite e g n s hn hfinite he hcut hg hg' hs hq hd (by omega)
    · exact infinite_middle_certificate e g n s he (by omega) hg hs hq hd

#print axioms root_two_obligations
end MO121687.Full

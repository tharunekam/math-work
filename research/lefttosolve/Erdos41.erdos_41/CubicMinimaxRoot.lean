import FastCubicRoot
import FrontierRationalMinimax

namespace Erdos41.PrefixSearch

/-- Erdős 41 is equivalent to divergence of the global, coordinate-attained
rational minimax values over all finite B₃ rows of each length. -/
theorem root_iff_unbounded_exact_rational_minimax :
    (type_of% @Erdos41.erdos_41) ↔
      ∀D : Nat, ∃n : Nat, D*FrontierRationalMinimax.common n <
        FrontierMinimax.numerator (FrontierRationalMinimax.common n) n :=
  root_iff_exact_bitset_deadline_obstruction.trans FrontierRationalMinimax.unbounded_iff

end Erdos41.PrefixSearch
#print axioms Erdos41.PrefixSearch.root_iff_unbounded_exact_rational_minimax

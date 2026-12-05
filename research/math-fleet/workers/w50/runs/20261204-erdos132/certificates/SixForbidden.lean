import AlgebraicCatalogue

namespace Erdos132.Coverage.SixForbidden

open Erdos132.Coverage.Catalogue Erdos132.Coverage.Early Erdos132.PatternRestriction

/-- Geometric impossibility at an exact catalogue ID. -/
def impossibleAt (index : Nat) : Prop :=
  ¬ Realizable (packed 6 (codes (numbered index)))

end Erdos132.Coverage.SixForbidden

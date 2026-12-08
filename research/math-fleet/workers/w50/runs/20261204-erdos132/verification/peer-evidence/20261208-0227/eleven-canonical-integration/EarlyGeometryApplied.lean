import EarlyGeometry
import AllEarly5
import AllEarly6
import AllActualExclusions

namespace Erdos132.Coverage.EarlyGeometry

open Erdos132.Coverage.Catalogue Erdos132.PatternRestriction

theorem six_site_root (d : Colouring 6 4) (realized : Realizable d) :
    ∃ id : Id, sites id = 6 ∧ ReducedExcluded.excluded id = false ∧
      Nonempty (Embedding (packed 6 (codes id)) d) :=
  six AlgebraicCatalogue.excluded_unrealizable Early.Level5.all_kept
    Early.Level6.all_kept d realized

end Erdos132.Coverage.EarlyGeometry

#print axioms Erdos132.Coverage.EarlyGeometry.six_site_root

import F6Exact1074
import F6Exact1075
import F6Exact1082
import F6Exact1085
import F6RupBlock081
import HistoricalCover
namespace Green17Bridge.Historical.F6Five
set_option maxRecDepth 150000
set_option maxHeartbeats 0
theorem exclude1074 : ExcludesCube counterexampleCNF ((historicalTree.guards [])[1074]!) :=
  F6Terminal1074.excludes _ (by decide +kernel)
#print axioms exclude1074

theorem exclude1075 : ExcludesCube counterexampleCNF ((historicalTree.guards [])[1075]!) :=
  F6Terminal1075.excludes _ (by decide +kernel)
#print axioms exclude1075

theorem exclude1082 : ExcludesCube counterexampleCNF ((historicalTree.guards [])[1082]!) :=
  F6Terminal1082.excludes _ (by decide +kernel)
#print axioms exclude1082

theorem exclude1085 : ExcludesCube counterexampleCNF ((historicalTree.guards [])[1085]!) :=
  F6Terminal1085.excludes _ (by decide +kernel)
#print axioms exclude1085

theorem exclude2038 : ExcludesCube counterexampleCNF ((historicalTree.guards [])[2038]!) :=
  F6Derived.exclude _ _ F6Derived.h25431 (by decide +kernel)
#print axioms exclude2038
end Green17Bridge.Historical.F6Five

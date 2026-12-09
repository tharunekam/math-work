import PhysicalCatalogueTransport
import CoreTwentyNineQuadraticBound
import CoreTwentyNineQuarticBound
import CoreTwentyNineSingleGramPage00
import CoreTwentyNineSingleGramPage01
import CoreTwentyNineSingleGramPage02
import CoreTwentyNineSingleGramPage03
import CoreTwentyNineSingleGramPage04
import CoreTwentyNineSingleGramPage05
import CoreTwentyNineSingleGramPage06
import CoreTwentyNineHigherExclusions

import CoreTwentyNineObserverRows

namespace Erdos132.CoreTwentyNineObserverEntries

open Erdos132.PlanarGram Erdos132.PhysicalCatalogueTransport
open scoped Classical

theorem targets_excluded (board : Finset Plane) (large : 9 ≤ board.card)
    (few : (board.offDiag.image (fun pair => dist pair.1 pair.2)).card ≤ 7) :
    ∀ i : Fin 141, ¬ Contains board (targets i) := by
  intro i
  fin_cases i
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes066552.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes166552.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes204665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes206465.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes206645.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes205466.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes205646.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes245660.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes246065.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes246605.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes245066.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes245606.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes256460.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes256640.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes255662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes255663.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes255446.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes256046.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes256406.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes266551.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes266552.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes266554.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes266005.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes266045.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes266115.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes266225.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes266335.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes322665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes355662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes366552.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes366225.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes405662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes406265.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes406625.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes405266.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes405626.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes422556.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes456260.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes456620.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes456062.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes456602.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes455226.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes456026.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes456206.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes466025.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes500662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes504662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes506462.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes506642.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes504266.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes504626.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes506246.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes506426.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes522661.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes522663.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes522664.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes522665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes522446.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes546260.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes546620.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes546062.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes546362.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes546602.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes544226.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes546026.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes546206.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes566240.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes566221.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes566002.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes566042.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes566332.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes566552.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes566223.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes566225.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes605462.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes605642.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes604265.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes604625.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes606245.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes606425.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes605246.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes605426.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes622550.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes622665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes622556.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes645260.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes645620.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes645062.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes645302.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes645362.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes645602.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes646025.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes646205.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes645026.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes645206.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes656240.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes656420.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes655002.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes655662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes656042.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes656402.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineSingleGram.Core29Spokes655226.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes022665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes122665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes155662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes166225.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes200665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes211665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes222665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes233665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes244665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes255660.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes255661.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes255664.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes255665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes255666.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes266550.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes266445.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes266555.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes422665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes455662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes466552.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes466225.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes511662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes522660.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes522662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes522666.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes533662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes555662.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes566220.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes566112.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes566222.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes566442.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes566224.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes566226.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes600225.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes655220.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes666552.no_realization (realizable actual)
  · intro actual
    exact Erdos132.CoreTwentyNineHigherGram.Spokes666225.no_realization (realizable actual)
  · exact Erdos132.CoreTwentyNineQuadraticBound.excludes_nine board large few
  · exact Erdos132.CoreTwentyNineQuarticBound.excludes_nine board large few

/-- All208 listed seven-site entries are impossible in a nine-or-larger
board with at most seven distances. Complete catalogue coverage supplies membership in this list. -/
theorem entries_excluded (board : Finset Plane) (large : 9 ≤ board.card)
    (few : (board.offDiag.image (fun pair => dist pair.1 pair.2)).card ≤ 7)
    (entry : Fin 208) : ¬ Contains board (entries entry) := by
  intro actual
  exact targets_excluded board large few (choice entry)
    (Erdos132.PhysicalCatalogueTransport.restrict (embedding entry) actual)

end Erdos132.CoreTwentyNineObserverEntries

#print axioms Erdos132.CoreTwentyNineObserverEntries.targets_excluded
#print axioms Erdos132.CoreTwentyNineObserverEntries.entries_excluded

import PhysicalCatalogueTransport
import Core5608SingleGramPage00
import Core5608SingleGramPage01
import Core5608SingleGramPage02
import Core5608SingleGramPage03
import Core5608HigherExclusions
import Core5608ObserverRows

namespace Erdos132.Core5608ObserverEntries

open Erdos132.PlanarGram Erdos132.PhysicalCatalogueTransport

theorem targets_excluded (board : Finset Plane) :
    ∀ index : Fin 35, ¬ Contains board (targets index) := by
  intro index
  fin_cases index
  · intro actual
    exact Erdos132.Core5608HigherGram.Spokes405665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608HigherGram.Spokes406556.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes410665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes415066.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes415606.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608HigherGram.Spokes415665.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608HigherGram.Spokes416556.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes450166.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes450616.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608HigherGram.Spokes450660.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes450661.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes451066.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes451606.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608HigherGram.Spokes451661.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608HigherGram.Spokes456006.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes456016.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608HigherGram.Spokes456116.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes460165.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608HigherGram.Spokes460550.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes460615.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes461065.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes461605.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608HigherGram.Spokes465005.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes465016.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes465106.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes610465.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes610645.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes640165.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes640615.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes641065.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes641605.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes645016.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes645106.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes660145.no_realization (realizable actual)
  · intro actual
    exact Erdos132.Core5608SingleGram.Core5608Spokes660415.no_realization (realizable actual)

theorem entries_excluded (board : Finset Plane) (entry : Fin 120) :
    ¬ Contains board (entries entry) := by
  intro actual
  exact targets_excluded board (choice entry)
    (Erdos132.PhysicalCatalogueTransport.restrict (embedding entry) actual)

end Erdos132.Core5608ObserverEntries

#print axioms Erdos132.Core5608ObserverEntries.targets_excluded
#print axioms Erdos132.Core5608ObserverEntries.entries_excluded

import Repeated41CatalogueRowsDataD20
import Repeated41CatalogueOrderD20
import Repeated41TailCatalogueRootWitnessD20

namespace Repeated41CatalogueRowsD20
open Repeated41CatalogueOrderD20 Erdos1052.Support53791.Catalogue

/-- All catalogue entries and all repeated-41 anchors are covered in their original order. -/
theorem classify (p d : ℕ) (mem : p ∈ primes ∨ p ∈ Repeated41TailRows.anchors)
    (prime : d.Prime) (large : 2657 ≤ d) (factor : p ∣ 4^d+1) :
    p = 5 ∨ p = 4434496357 ∧ d = 369541363 := by
  obtain ⟨r, ok, _⟩ := certified_row p mem
  exact sound p d r ok prime large factor
    Repeated41TailCatalogueRootWitnessD20.prime369541363

#print axioms classify
end Repeated41CatalogueRowsD20

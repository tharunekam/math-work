import CatalogueOrder
import AdjacentCatalogue
import ExtensionCatalogue
import ContiguousSharp

namespace Erdos142Interval90.CertifiedContiguous

open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CatalogueCNF
open Erdos142Interval90.ExtensionClosure Erdos142Interval90.ContiguousReduction
open Erdos142Interval90.AdjacentHalves

/-- The 2,892 actual prefix bounds, the complete one-site extension witnesses
and the two extremizing prefixes leave only catalogue coverage to check. -/
theorem of_original_coverage
    (classification : ∀ {v : Nat → Bool}, Free v 45 → 23 ≤ count v 0 45 →
      ∃ m ∈ CatalogueOrder.original, Contains v 45 m)
    {s : Nat → Bool} (free : Free s 90) :
    (41 ≤ count s 0 90 → count s 0 45 ≤ 22 ∧ count s 45 45 ≤ 22) ∧ count s 0 90 ≤ 44 := by
  have cover {v : Nat → Bool} (fv : Free v 45) (dense : 23 ≤ count v 0 45) :
      ∃ m ∈ CatalogueOrder.sorted, Contains v 45 m := by
    obtain ⟨m,hm,member⟩ := classification fv dense
    exact ⟨m,CatalogueOrder.listed hm,member⟩
  apply both_halves_and_upper _ free
  intro v fv large
  exact prefix_of_large CatalogueOrder.size_and_mask ExtensionCatalogue.closed cover
    AdjacentCatalogue.upper ContiguousExtreme0.upper ContiguousExtreme1.upper fv large

end Erdos142Interval90.CertifiedContiguous

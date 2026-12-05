import CatalogueOrder
import Archive45Coverage
import AdjacentCatalogue
import ExtensionCatalogue
import ContiguousSharp

namespace Erdos142Interval90.CertifiedContiguous

open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CatalogueCNF
open Erdos142Interval90.ExtensionClosure Erdos142Interval90.ContiguousReduction
open Erdos142Interval90.AdjacentHalves

private theorem coverage {s : Nat → Bool} (free : Free s 45) (enough : 23 ≤ count s 0 45) :
    ∃ m ∈ CatalogueOrder.sorted, Contains s 45 m := by
  obtain ⟨m,member,inc⟩ := Archive45.GeometricCoverage.covered free enough
  exact ⟨m,CatalogueOrder.listed member,inc⟩

/-- A 90-position selector with at least 41 points has at most 22 points in
each contiguous half. These inequalities also give a universal bound of 44. -/
theorem upper_and_halves {s : Nat → Bool} (free : Free s 90) :
    (41 ≤ count s 0 90 → count s 0 45 ≤ 22 ∧ count s 45 45 ≤ 22) ∧ count s 0 90 ≤ 44 := by
  apply both_halves_and_upper _ free
  intro v fv large
  exact prefix_of_large CatalogueOrder.size_and_mask ExtensionCatalogue.closed
    coverage AdjacentCatalogue.upper ContiguousExtreme0.upper ContiguousExtreme1.upper fv large

#print axioms upper_and_halves
end Erdos142Interval90.CertifiedContiguous

import PopularCircumcenters

namespace Erdos132.CircumcenterReceipt

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.PopularCircumcenters (centers popular)
open OMA.S_erdos_132 (rareDistances)

theorem exact (A : Finset Plane) :
    A.card ≤ (2*(rareDistances A).card+1)*((centers A (popular A)).card+1) :=
  PopularCircumcenters.size_bound A

theorem two_or_one_third (A : Finset Plane) :
    2 ≤ (rareDistances A).card ∨ A.card ≤ 3*((centers A (popular A)).card+1) := by
  by_cases h : 2 ≤ (rareDistances A).card
  · exact Or.inl h
  · exact Or.inr (PopularCircumcenters.at_most_one A (by omega))

end Erdos132.CircumcenterReceipt
#print axioms Erdos132.CircumcenterReceipt.exact
#print axioms Erdos132.CircumcenterReceipt.two_or_one_third

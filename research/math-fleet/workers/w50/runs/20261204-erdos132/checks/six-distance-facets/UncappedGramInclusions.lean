import PackedSubword

namespace Erdos132.UncappedGramInclusions
open Erdos132.PackedSubword (accepts)
structure Inclusion where
  sitesCount : Nat
  colourCount : Nat
  measuredWord : Nat
  excludedWord : Nat
  siteMap : Nat
  colourMap : Nat
def Inclusion.valid (r : Inclusion) : Bool :=
  accepts r.sitesCount 5 6 r.colourCount r.measuredWord r.excludedWord r.siteMap r.colourMap
theorem observed_subword {rows : List Inclusion} (green : rows.all Inclusion.valid=true)
    (r : Inclusion) (inGroup : r∈rows) : accepts r.sitesCount 5 6 r.colourCount
    r.measuredWord r.excludedWord r.siteMap r.colourMap=true :=
  List.all_eq_true.mp green r inGroup
end Erdos132.UncappedGramInclusions
#print axioms Erdos132.UncappedGramInclusions.observed_subword

/- SPDX-License-Identifier: Apache-2.0
Finite physical event certificates generated from all ternary adjacent-gap profiles
with 4 left and 3 right leaves, and rechecked by Lean.
-/
import W19ExactWord
namespace W19FourLeafWords
open W19ExactBoard W19ExactWord W19ExactChoices W19ExactFinish W19GlobalTurns
abbrev Entry := List ℕ × List ℕ × List Event

private def profile11111 : Entry :=
  ([1,0,3],[1,0,2],
   [⟨.a,.both,.fresh .both [] (.down .both [] (.down .both [.both,.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [] (.down .both [.both,.both,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [.both,.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile11112 : Entry :=
  ([1,0,3],[1,1,1,0],
   [⟨.a,.both,.fresh .both [] (.down .both [] (.down .both [.both,.second,.both,.first] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.first] (.down .both [.second,.both,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile11113 : Entry :=
  ([1,0,3],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [] (.down .both [.both,.second,.both,.first] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [] (.down .both [.second,.both,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile11121 : Entry :=
  ([1,0,3],[1,1,0,1],
   [⟨.a,.both,.fresh .both [] (.down .both [] (.down .both [.second,.second,.both,.first,.first] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.first] (.down .both [.second,.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[.both])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.second])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile11122 : Entry :=
  ([1,0,3],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [] (.down .both [.second,.second,.both,.first,.first] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.first,.first] (.down .both [.second,.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.first,.both,.second,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile11123 : Entry :=
  ([1,0,3],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [] (.down .both [.second,.second,.both,.first,.first] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.first] (.down .both [.second,.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [.first] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.second]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile11131 : Entry :=
  ([1,0,3],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [] (.down .both [] (.down .both [.second,.second,.both,.first,.first] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [] (.down .both [.second,.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.both,[]),(.first,[.both])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile11132 : Entry :=
  ([1,0,3],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [] (.down .both [.second,.second,.both,.first,.first] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [] (.down .both [.second,.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[.both]),(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile11133 : Entry :=
  ([1,0,3],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [] (.down .both [.second,.second,.both,.first,.first] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first,.first] (.down .both [] (.down .both [.second,.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .first [.first,.both,.second,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile11211 : Entry :=
  ([1,1,2,0],[1,0,2],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.second] (.down .both [.both,.both] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [.both,.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile11212 : Entry :=
  ([1,1,2,0],[1,1,1,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both] (.down .both [.both,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩])

private def profile11213 : Entry :=
  ([1,1,2,0],[2,0,1,0,0],
   [⟨.a,.first,.fresh .both [] (.down .both [.both] (.down .first [.first,.both,.second,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.both] (.down .first [] (.down .first [.first] .stay))⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[.second,.second])]⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [.first] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[.second])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile11221 : Entry :=
  ([1,1,2,0],[1,1,0,1],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both] (.down .both [.second,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.first])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩])

private def profile11222 : Entry :=
  ([1,1,2,0],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.first,.both] (.down .both [.second,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.second,.both,.first] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩])

private def profile11223 : Entry :=
  ([1,1,2,0],[2,1,0,0,0,0],
   [⟨.a,.first,.fresh .both [] (.down .both [.both] (.down .first [.first,.both,.second,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.both] (.down .first [.first] (.down .first [] .stay))⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[.second,.second])]⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [.first] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.second]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile11231 : Entry :=
  ([1,1,2,0],[2,0,0,0,1],
   [⟨.a,.first,.fresh .both [] (.down .both [.both] (.down .first [.both,.both,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.both] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[.both,.second])]⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again [(.both,[]),(.first,[.both,.second])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile11232 : Entry :=
  ([1,1,2,0],[2,0,0,1,0,0],
   [⟨.a,.first,.fresh .both [] (.down .both [.both] (.down .first [.both,.both,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.both] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both]),(.both,[.second,.second])]⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.first]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩])

private def profile11233 : Entry :=
  ([1,1,2,0],[3,0,0,0,0,0,0],
   [⟨.a,.first,.fresh .both [] (.down .both [.both] (.down .first [.first,.both,.second,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.first,.both] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[.second,.second])]⟩,
    ⟨.c,.first,.fresh .first [.first,.both,.second,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile11311 : Entry :=
  ([2,0,2,0,0],[1,0,2],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [] (.down .both [.both,.both] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [.both,.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile11312 : Entry :=
  ([2,0,2,0,0],[1,1,1,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.first] (.down .both [.both,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile11313 : Entry :=
  ([2,0,2,0,0],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.both,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile11321 : Entry :=
  ([2,0,2,0,0],[1,1,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.both,.first] .stay))⟩,
    ⟨.b,.second,.fresh .both [.second] (.down .both [.first] (.down .second [.both,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile11322 : Entry :=
  ([2,0,2,0,0],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.both,.first] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.first,.first] (.down .both [.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.both,.second,.both] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile11323 : Entry :=
  ([2,0,2,0,0],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.both,.first] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.first] (.down .both [.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .both [.both] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile11331 : Entry :=
  ([2,0,2,0,0],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.both,[]),(.first,[.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile11332 : Entry :=
  ([2,0,2,0,0],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.first]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[.both]),(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile11333 : Entry :=
  ([2,0,2,0,0],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first,.both] (.down .both [] (.down .both [.second,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.second,.both,.first] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile12111 : Entry :=
  ([1,1,1,1],[1,0,2],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.second] (.down .both [.both,.first] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [.first,.both,.second] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile12112 : Entry :=
  ([1,1,1,1],[1,1,1,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile12113 : Entry :=
  ([1,1,1,1],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.second,.fresh .both [.first] (.down .second [.both] (.down .second [.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [.both] (.down .both [] (.down .second [.both,.first] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.both,.second])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile12121 : Entry :=
  ([1,1,1,1],[1,1,0,1],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[.both])]⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.both,.again []⟩])

private def profile12122 : Entry :=
  ([1,1,1,1],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both,.first] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.a,.second,.again [(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile12123 : Entry :=
  ([1,1,1,1],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.both] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.a,.second,.again [(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile12131 : Entry :=
  ([1,1,1,1],[2,0,0,0,1],
   [⟨.a,.first,.fresh .both [] (.down .both [.both] (.down .first [.both,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.both] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[.both])]⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[.first])]⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile12132 : Entry :=
  ([1,1,1,1],[2,0,0,1,0,0],
   [⟨.a,.first,.fresh .both [] (.down .both [.both] (.down .first [.both,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.both] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both]),(.both,[.second])]⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[.both]),(.first,[])]⟩,
    ⟨.a,.second,.again [(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[.both])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.both,.again []⟩])

private def profile12133 : Entry :=
  ([1,1,1,1],[3,0,0,0,0,0,0],
   [⟨.a,.first,.fresh .both [] (.down .both [.both] (.down .first [.both,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.both,.first] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[.second])]⟩,
    ⟨.c,.first,.fresh .first [.first,.both,.second,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.second,.again [(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile12211 : Entry :=
  ([1,2,1,0,0],[1,0,2],
   [⟨.a,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.second,.second] (.down .both [.both,.first] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [.first,.both,.second] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile12212 : Entry :=
  ([1,2,1,0,0],[1,1,1,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both,.second] (.down .both [.both] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile12213 : Entry :=
  ([1,2,1,0,0],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.second,.both,.first] (.down .both [.both] .stay))⟩,
    ⟨.b,.second,.fresh .both [.first] (.down .second [.both,.second] (.down .second [.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [.both] (.down .both [] (.down .second [.both,.first] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile12221 : Entry :=
  ([1,2,1,0,0],[1,1,0,1],
   [⟨.a,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both,.second] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[.first])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile12222 : Entry :=
  ([1,2,1,0,0],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩])

private def profile12223 : Entry :=
  ([1,2,1,0,0],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.second,.both,.first] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.both,.second] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile12231 : Entry :=
  ([1,2,1,0,0],[2,0,0,0,1],
   [⟨.a,.first,.fresh .both [] (.down .both [.both,.both] (.down .first [.both,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.both] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second,.second]),(.both,[.both])]⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[.first])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile12232 : Entry :=
  ([1,2,1,0,0],[2,0,0,1,0,0],
   [⟨.a,.first,.fresh .both [] (.down .both [.second,.both,.first] (.down .first [.both,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.both] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second,.both]),(.both,[.second])]⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[.both]),(.first,[])]⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩])

private def profile12233 : Entry :=
  ([1,2,1,0,0],[3,0,0,0,0,0,0],
   [⟨.a,.first,.fresh .both [] (.down .both [.second,.both,.first] (.down .first [.both,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.both,.first] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second,.second]),(.both,[.second])]⟩,
    ⟨.c,.first,.fresh .first [.first,.both,.second,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile12311 : Entry :=
  ([2,1,1,0,0,0],[1,0,2],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.second] (.down .both [.both,.first] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [.first,.both,.second] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile12312 : Entry :=
  ([2,1,1,0,0,0],[1,1,1,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile12313 : Entry :=
  ([2,1,1,0,0,0],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.second] (.down .both [.both] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile12321 : Entry :=
  ([2,1,1,0,0,0],[1,1,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.both] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[.first])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile12322 : Entry :=
  ([2,1,1,0,0,0],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.both,.first] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile12323 : Entry :=
  ([2,1,1,0,0,0],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile12331 : Entry :=
  ([2,1,1,0,0,0],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.second] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.both,[]),(.first,[.both])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile12332 : Entry :=
  ([2,1,1,0,0,0],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.second] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.first]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[.both]),(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile12333 : Entry :=
  ([2,1,1,0,0,0],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first,.both] (.down .both [.second] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.second,.both,.first] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile13111 : Entry :=
  ([2,0,1,0,1],[1,0,2],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [] (.down .both [.both,.first] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [.first,.both,.second] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile13112 : Entry :=
  ([2,0,1,0,1],[1,1,1,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [] (.down .second [.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .both [.both] (.down .second [.both,.first] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.both,[.first]),(.first,[.both,.second])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile13113 : Entry :=
  ([2,0,1,0,1],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile13121 : Entry :=
  ([2,0,1,0,1],[1,1,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [] (.down .second [.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .second [.both,.first] (.down .second [] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.second])]⟩,
    ⟨.b,.first,.again [(.first,[.both]),(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.both,.first])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again [(.first,[.first])]⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩])

private def profile13122 : Entry :=
  ([2,0,1,0,1],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [] (.down .second [.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .second [.both,.first,.both] (.down .second [] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[.both,.first]),(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile13123 : Entry :=
  ([2,0,1,0,1],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.first] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile13131 : Entry :=
  ([2,0,1,0,1],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.both,.again []⟩])

private def profile13132 : Entry :=
  ([2,0,1,0,1],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.first]),(.both,[.second])]⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile13133 : Entry :=
  ([2,0,1,0,1],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.first] (.down .both [] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.second])]⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile13211 : Entry :=
  ([2,0,1,1,0,0],[1,0,2],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [] (.down .both [.both,.first] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [.first,.both,.second] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile13212 : Entry :=
  ([2,0,1,1,0,0],[1,1,1,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [] (.down .second [.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .both [.both] (.down .second [.both,.first] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.both,[.both]),(.first,[.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩])

private def profile13213 : Entry :=
  ([2,0,1,1,0,0],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile13221 : Entry :=
  ([2,0,1,1,0,0],[1,1,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [] (.down .second [.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .second [.both,.first] (.down .second [] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.second])]⟩,
    ⟨.b,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.both,.again [(.both,[.first])]⟩,
    ⟨.c,.first,.again [(.first,[.first])]⟩,
    ⟨.a,.second,.again [(.second,[.both,.first]),(.second,[])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩])

private def profile13222 : Entry :=
  ([2,0,1,1,0,0],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [] (.down .second [.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .second [.both,.both,.first] (.down .second [] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.both,.first]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.second,.again [(.second,[.both,.first]),(.second,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩])

private def profile13223 : Entry :=
  ([2,0,1,1,0,0],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.first] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile13231 : Entry :=
  ([2,0,1,1,0,0],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[.first])]⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile13232 : Entry :=
  ([2,0,1,1,0,0],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩])

private def profile13233 : Entry :=
  ([2,0,1,1,0,0],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.first] (.down .both [] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[])]⟩,
    ⟨.a,.second,.again [(.second,[.both,.first]),(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile13311 : Entry :=
  ([3,0,1,0,0,0,0],[1,0,2],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.second] (.down .both [] (.down .both [.both,.first] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [.first,.both,.second] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile13312 : Entry :=
  ([3,0,1,0,0,0,0],[1,1,1,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both,.second] (.down .second [] (.down .second [.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .both [.both] (.down .second [.both,.first] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.both,[.first]),(.first,[.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile13313 : Entry :=
  ([3,0,1,0,0,0,0],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile13321 : Entry :=
  ([3,0,1,0,0,0,0],[1,1,0,1],
   [⟨.a,.both,.fresh .both [.second,.both,.first] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.second,.fresh .second [.second,.both] (.down .second [] (.down .second [.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .second [.both,.first] (.down .second [] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.both]),(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.first])]⟩,
    ⟨.c,.first,.again [(.first,[.first])]⟩,
    ⟨.a,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile13322 : Entry :=
  ([3,0,1,0,0,0,0],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both,.second] (.down .second [] (.down .second [.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .second [.both,.first,.both] (.down .second [] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[.both,.first]),(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile13323 : Entry :=
  ([3,0,1,0,0,0,0],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [.first] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile13331 : Entry :=
  ([3,0,1,0,0,0,0],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.first])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile13332 : Entry :=
  ([3,0,1,0,0,0,0],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.first]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile13333 : Entry :=
  ([3,0,1,0,0,0,0],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile21111 : Entry :=
  ([1,1,0,2],[1,0,2],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.second] (.down .both [.first,.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .both [] (.down .first [.first,.both,.second,.second] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.both,.first,.both])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.second,.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile21112 : Entry :=
  ([1,1,0,2],[1,1,1,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both] (.down .both [.first] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.a,.first,.again [(.first,[.both,.second,.both])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.both,.second])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile21113 : Entry :=
  ([1,1,0,2],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.second] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [.first] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.both,.both,.first])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[.second])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.second,.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile21121 : Entry :=
  ([1,1,0,2],[1,1,0,1],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both,.both])]⟩,
    ⟨.b,.both,.again [(.both,[.both,.second])]⟩,
    ⟨.c,.both,.again [(.both,[.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile21122 : Entry :=
  ([1,1,0,2],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both,.first] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.first,.both,.second] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.second,.both,.first])]⟩,
    ⟨.b,.both,.again [(.both,[.second,.second])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile21123 : Entry :=
  ([1,1,0,2],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.second,.both,.first])]⟩,
    ⟨.b,.second,.again [(.second,[.both,.second])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile21131 : Entry :=
  ([1,1,0,2],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.second] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.second,.both,.first,.first])]⟩,
    ⟨.c,.first,.again [(.both,[]),(.first,[.both])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.second,.second])]⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile21132 : Entry :=
  ([1,1,0,2],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.second] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.second,.both,.first,.first])]⟩,
    ⟨.c,.first,.again [(.first,[.both]),(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.second,.second])]⟩,
    ⟨.c,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile21133 : Entry :=
  ([1,1,0,2],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first,.first] (.down .both [.second] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .first [.first,.both,.second,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.second,.both,.first,.first])]⟩,
    ⟨.c,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.second,.second])]⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile21211 : Entry :=
  ([1,2,0,1,0],[1,0,2],
   [⟨.a,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.second,.second] (.down .both [.first,.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .both [] (.down .first [.first,.both,.second,.second] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile21212 : Entry :=
  ([1,2,0,1,0],[1,1,1,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both,.second] (.down .both [.first] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.a,.first,.again [(.first,[.both,.second])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile21213 : Entry :=
  ([1,2,0,1,0],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.second,.both,.first] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.second,.second] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [.first] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[.second])]⟩,
    ⟨.a,.first,.again [(.first,[.both])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile21221 : Entry :=
  ([1,2,0,1,0],[1,1,0,1],
   [⟨.a,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both,.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[.both])]⟩,
    ⟨.c,.both,.again [(.both,[.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile21222 : Entry :=
  ([1,2,0,1,0],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩])

private def profile21223 : Entry :=
  ([1,2,0,1,0],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.second,.both,.first] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.second,.both] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [.first] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.second]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[.first])]⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩])

private def profile21231 : Entry :=
  ([1,2,0,1,0],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [] (.down .both [.second,.both,.first] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.second,.second] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.first,.again [(.both,[]),(.first,[.both])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[.first])]⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile21232 : Entry :=
  ([1,2,0,1,0],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.second,.both,.first] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.second,.second] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.first,.again [(.first,[.both]),(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[.first])]⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile21233 : Entry :=
  ([1,2,0,1,0],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.second,.both,.first] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first,.first] (.down .both [.second,.second] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .first [.first,.both,.second,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[.first])]⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile21311 : Entry :=
  ([2,1,0,1,0,0],[1,0,2],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.second] (.down .both [.first,.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .both [] (.down .first [.first,.both,.second,.second] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile21312 : Entry :=
  ([2,1,0,1,0,0],[1,1,1,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.both] (.down .both [.first] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.a,.first,.again [(.first,[.both,.second])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile21313 : Entry :=
  ([2,1,0,1,0,0],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.second] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [.both] (.down .both [] (.down .first [.both,.second] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile21321 : Entry :=
  ([2,1,0,1,0,0],[1,1,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[.both])]⟩,
    ⟨.c,.both,.again [(.both,[.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile21322 : Entry :=
  ([2,1,0,1,0,0],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.both,.first] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile21323 : Entry :=
  ([2,1,0,1,0,0],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile21331 : Entry :=
  ([2,1,0,1,0,0],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.both,[]),(.first,[.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile21332 : Entry :=
  ([2,1,0,1,0,0],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[.both,.first]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[.both]),(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile21333 : Entry :=
  ([2,1,0,1,0,0],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first,.both] (.down .both [.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.second,.both,.first] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile22111 : Entry :=
  ([1,2,0,0,1],[1,0,2],
   [⟨.a,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.second,.fresh .both [] (.down .second [.both,.second] (.down .second [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [.first,.both,.second] .stay))⟩,
    ⟨.b,.first,.again [(.first,[.both,.first])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile22112 : Entry :=
  ([1,2,0,0,1],[1,1,1,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.second,.both] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .both [.both] (.down .first [.both,.second] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile22113 : Entry :=
  ([1,2,0,0,1],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.second,.both,.first] (.down .both [] .stay))⟩,
    ⟨.b,.second,.fresh .both [.first] (.down .second [.second,.both] (.down .second [] .stay))⟩,
    ⟨.c,.second,.fresh .both [.both] (.down .both [] (.down .second [.both,.first] .stay))⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both])]⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩])

private def profile22121 : Entry :=
  ([1,2,0,0,1],[1,1,0,1],
   [⟨.a,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both,.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.first])]⟩,
    ⟨.c,.first,.again [(.first,[.both,.second])]⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile22122 : Entry :=
  ([1,2,0,0,1],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile22123 : Entry :=
  ([1,2,0,0,1],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.second,.both] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.a,.second,.again [(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile22131 : Entry :=
  ([1,2,0,0,1],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [] (.down .both [.second,.both,.first] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.second,.second] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.first,.again [(.both,[]),(.first,[.both])]⟩,
    ⟨.a,.second,.again [(.second,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile22132 : Entry :=
  ([1,2,0,0,1],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.second,.both,.first] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.second,.second] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.first,.again [(.first,[.both]),(.first,[])]⟩,
    ⟨.a,.second,.again [(.second,[.both])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile22133 : Entry :=
  ([1,2,0,0,1],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.second,.both,.first] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first,.first] (.down .both [.second,.second] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .first [.first,.both,.second,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.second,.again [(.second,[.both])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile22211 : Entry :=
  ([1,3,0,0,0,0],[1,0,2],
   [⟨.a,.both,.fresh .both [] (.down .both [.second,.both,.first,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.second,.second,.second] (.down .both [.first,.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .both [] (.down .first [.first,.both,.second,.second] .stay))⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again [(.first,[])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile22212 : Entry :=
  ([1,3,0,0,0,0],[1,1,1,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.first,.both,.second,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.second,.both,.second] (.down .both [.first] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.a,.first,.again [(.first,[])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile22213 : Entry :=
  ([1,3,0,0,0,0],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.second,.both,.both,.first] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.second,.second,.second] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [.first] .stay))⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[.second])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile22221 : Entry :=
  ([1,3,0,0,0,0],[1,1,0,1],
   [⟨.a,.both,.fresh .both [] (.down .both [.both,.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both,.second,.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.first])]⟩,
    ⟨.c,.first,.again [(.first,[.both,.second])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile22222 : Entry :=
  ([1,3,0,0,0,0],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both,.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both,.both,.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile22223 : Entry :=
  ([1,3,0,0,0,0],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both,.second,.both,.first] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.second,.both,.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile22231 : Entry :=
  ([1,3,0,0,0,0],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [] (.down .both [.second,.second,.both,.first,.first] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.second,.second,.second] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.first,.again [(.both,[]),(.first,[.both])]⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile22232 : Entry :=
  ([1,3,0,0,0,0],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.second,.second,.both,.first,.first] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.second,.second,.second] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.first,.again [(.first,[.both]),(.first,[])]⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile22233 : Entry :=
  ([1,3,0,0,0,0],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.second,.second,.both,.first,.first] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first,.first] (.down .both [.second,.second,.second] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .first [.first,.both,.second,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile22311 : Entry :=
  ([2,2,0,0,0,0,0],[1,0,2],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.second,.both,.first] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.second,.second] (.down .both [.first,.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .both [] (.down .first [.first,.both,.second,.second] .stay))⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again [(.first,[])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile22312 : Entry :=
  ([2,2,0,0,0,0,0],[1,1,1,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.first,.both,.second] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.second,.both] (.down .both [.first] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.a,.first,.again [(.first,[])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile22313 : Entry :=
  ([2,2,0,0,0,0,0],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.second,.second] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [.both] (.down .both [] (.down .first [.both,.second] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile22321 : Entry :=
  ([2,2,0,0,0,0,0],[1,1,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.both,.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.first])]⟩,
    ⟨.c,.first,.again [(.first,[.both,.second])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile22322 : Entry :=
  ([2,2,0,0,0,0,0],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile22323 : Entry :=
  ([2,2,0,0,0,0,0],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.both,.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile22331 : Entry :=
  ([2,2,0,0,0,0,0],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.second,.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.both,[]),(.first,[.both])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile22332 : Entry :=
  ([2,2,0,0,0,0,0],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.second,.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[.both,.first]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[.both]),(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile22333 : Entry :=
  ([2,2,0,0,0,0,0],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first,.both] (.down .both [.second,.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.second,.both,.first] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile23111 : Entry :=
  ([2,1,0,0,0,1],[1,0,2],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.second,.fresh .both [.second] (.down .second [.both] (.down .second [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [.first,.both,.second] .stay))⟩,
    ⟨.b,.first,.again [(.first,[.both,.first])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile23112 : Entry :=
  ([2,1,0,0,0,1],[1,1,1,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [.second] (.down .second [] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .both [.both] (.down .second [.both,.first] .stay))⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.both,[.first]),(.first,[.both,.second])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile23113 : Entry :=
  ([2,1,0,0,0,1],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.second] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [.both] (.down .both [] (.down .first [.both,.second] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile23121 : Entry :=
  ([2,1,0,0,0,1],[1,1,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.first])]⟩,
    ⟨.c,.first,.again [(.first,[.both,.second])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile23122 : Entry :=
  ([2,1,0,0,0,1],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.both,.first] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.first,.both,.second] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile23123 : Entry :=
  ([2,1,0,0,0,1],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile23131 : Entry :=
  ([2,1,0,0,0,1],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.both,.again []⟩])

private def profile23132 : Entry :=
  ([2,1,0,0,0,1],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.first]),(.both,[.second])]⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile23133 : Entry :=
  ([2,1,0,0,0,1],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.first] (.down .both [.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.second])]⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile23211 : Entry :=
  ([2,1,0,0,1,0,0],[1,0,2],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.second,.fresh .both [.second] (.down .second [.both] (.down .second [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [.first,.both,.second] .stay))⟩,
    ⟨.b,.first,.again [(.first,[.both,.first])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile23212 : Entry :=
  ([2,1,0,0,1,0,0],[1,1,1,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [.second] (.down .second [] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .both [.both] (.down .second [.both,.first] .stay))⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.both,[.both]),(.first,[.both])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩])

private def profile23213 : Entry :=
  ([2,1,0,0,1,0,0],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.second] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [.both] (.down .both [] (.down .first [.both,.second] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile23221 : Entry :=
  ([2,1,0,0,1,0,0],[1,1,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.first])]⟩,
    ⟨.c,.first,.again [(.first,[.both,.second])]⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile23222 : Entry :=
  ([2,1,0,0,1,0,0],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.both,.first] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.first,.both,.second] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile23223 : Entry :=
  ([2,1,0,0,1,0,0],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile23231 : Entry :=
  ([2,1,0,0,1,0,0],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[.first])]⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile23232 : Entry :=
  ([2,1,0,0,1,0,0],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩])

private def profile23233 : Entry :=
  ([2,1,0,0,1,0,0],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.first] (.down .both [.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[])]⟩,
    ⟨.a,.second,.again [(.second,[.both,.first]),(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile23311 : Entry :=
  ([3,1,0,0,0,0,0,0],[1,0,2],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.second,.fresh .both [.second,.second] (.down .second [.both] (.down .second [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [.first,.both,.second] .stay))⟩,
    ⟨.b,.first,.again [(.first,[.both,.first])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile23312 : Entry :=
  ([3,1,0,0,0,0,0,0],[1,1,1,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both,.second] (.down .second [.second] (.down .second [] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .both [.both] (.down .second [.both,.first] .stay))⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.both,[.first]),(.first,[.both])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile23313 : Entry :=
  ([3,1,0,0,0,0,0,0],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [.second] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [.both] (.down .both [] (.down .first [.both,.second] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile23321 : Entry :=
  ([3,1,0,0,0,0,0,0],[1,1,0,1],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.second] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.first])]⟩,
    ⟨.c,.first,.again [(.first,[.both,.second])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile23322 : Entry :=
  ([3,1,0,0,0,0,0,0],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.second] (.down .both [.both,.first] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.first,.both,.second] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile23323 : Entry :=
  ([3,1,0,0,0,0,0,0],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile23331 : Entry :=
  ([3,1,0,0,0,0,0,0],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.first])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile23332 : Entry :=
  ([3,1,0,0,0,0,0,0],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.first]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile23333 : Entry :=
  ([3,1,0,0,0,0,0,0],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.both] (.down .both [.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile31111 : Entry :=
  ([2,0,0,0,2],[1,0,2],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [] (.down .both [.first,.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .both [] (.down .first [.first,.both,.second,.second] .stay))⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first,.both])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second,.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile31112 : Entry :=
  ([2,0,0,0,2],[1,1,1,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.first] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.both,.second] (.down .first [.first] .stay))⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first,.both])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again [(.both,[.second])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second,.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile31113 : Entry :=
  ([2,0,0,0,2],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.first] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.a,.first,.again [(.both,[]),(.first,[.both,.second,.both])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.both,[]),(.second,[.both,.second])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile31121 : Entry :=
  ([2,0,0,0,2],[1,1,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.first] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first,.both])]⟩,
    ⟨.c,.first,.again [(.first,[.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second,.second])]⟩,
    ⟨.c,.second,.again [(.second,[.second])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile31122 : Entry :=
  ([2,0,0,0,2],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.first,.first] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.first,.both,.second,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first,.both])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second,.second])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile31123 : Entry :=
  ([2,0,0,0,2],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.first] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.first,.again [(.both,[]),(.first,[.both,.second,.both])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.both,[]),(.second,[.both,.second])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile31131 : Entry :=
  ([2,0,0,0,2],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both,.both])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.both,.second])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile31132 : Entry :=
  ([2,0,0,0,2],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.second,.both,.first])]⟩,
    ⟨.b,.both,.again [(.both,[.first]),(.both,[.second,.second])]⟩,
    ⟨.c,.first,.again [(.first,[.both,.second]),(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile31133 : Entry :=
  ([2,0,0,0,2],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.first] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.first,.both,.second] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.second,.both,.first])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.second,.second])]⟩,
    ⟨.c,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile31211 : Entry :=
  ([2,0,0,1,1,0],[1,0,2],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [] (.down .both [.first,.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .both [] (.down .first [.first,.both,.second,.second] .stay))⟩,
    ⟨.a,.second,.again [(.both,[.both]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second]),(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile31212 : Entry :=
  ([2,0,0,1,1,0],[1,1,1,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.first] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.both,.second] (.down .first [.first] .stay))⟩,
    ⟨.a,.second,.again [(.both,[.both]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again [(.both,[.second])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second]),(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile31213 : Entry :=
  ([2,0,0,1,1,0],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.first] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.a,.first,.again [(.both,[.both]),(.first,[.both,.second])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.both,[.second]),(.second,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile31221 : Entry :=
  ([2,0,0,1,1,0],[1,1,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.first] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.both,[.both]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again [(.first,[.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second]),(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[.second])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile31222 : Entry :=
  ([2,0,0,1,1,0],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.first,.first] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.first,.both,.second,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.both,[.both]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second]),(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile31223 : Entry :=
  ([2,0,0,1,1,0],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.first] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.first,.again [(.both,[.both]),(.first,[.both,.second])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.both,[.second]),(.second,[.both])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile31231 : Entry :=
  ([2,0,0,1,1,0],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[.both])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile31232 : Entry :=
  ([2,0,0,1,1,0],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[.both]),(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩])

private def profile31233 : Entry :=
  ([2,0,0,1,1,0],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.first,.both,.second] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.first,.again [(.both,[.both]),(.first,[.both,.second])]⟩,
    ⟨.b,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[.second])]⟩,
    ⟨.c,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile31311 : Entry :=
  ([3,0,0,0,1,0,0],[1,0,2],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.second] (.down .both [] (.down .both [.first,.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .both [] (.down .first [.first,.both,.second,.second] .stay))⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile31312 : Entry :=
  ([3,0,0,0,1,0,0],[1,1,1,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.second] (.down .both [.first] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.both,.second] (.down .first [.first] .stay))⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again [(.both,[.second])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile31313 : Entry :=
  ([3,0,0,0,1,0,0],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [] (.down .both [.first] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.a,.first,.again [(.both,[]),(.first,[.both,.second])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.both,[]),(.second,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile31321 : Entry :=
  ([3,0,0,0,1,0,0],[1,1,0,1],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.second] (.down .both [.first] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again [(.first,[.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[.second])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile31322 : Entry :=
  ([3,0,0,0,1,0,0],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.second] (.down .both [.first,.first] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.first,.both,.second,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile31323 : Entry :=
  ([3,0,0,0,1,0,0],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [.first] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.first,.again [(.both,[]),(.first,[.both,.second])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.both,[]),(.second,[.both])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile31331 : Entry :=
  ([3,0,0,0,1,0,0],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile31332 : Entry :=
  ([3,0,0,0,1,0,0],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[.first]),(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile31333 : Entry :=
  ([3,0,0,0,1,0,0],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile32111 : Entry :=
  ([2,0,0,1,0,1],[1,0,2],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [] (.down .second [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [.first,.both,.second] .stay))⟩,
    ⟨.b,.first,.again [(.both,[.second]),(.first,[.both,.first])]⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile32112 : Entry :=
  ([2,0,0,1,0,1],[1,1,1,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [] (.down .second [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.again [(.both,[.both]),(.both,[.first])]⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile32113 : Entry :=
  ([2,0,0,1,0,1],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [.both] (.down .both [] (.down .first [.both,.second] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.second,.again [(.second,[.both]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile32121 : Entry :=
  ([2,0,0,1,0,1],[1,1,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [] (.down .second [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[.both])]⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.both,.again []⟩])

private def profile32122 : Entry :=
  ([2,0,0,1,0,1],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [] (.down .second [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.again [(.both,[.both,.first]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.a,.second,.again [(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile32123 : Entry :=
  ([2,0,0,1,0,1],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.first] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .both [.both] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.second,.again [(.second,[.both]),(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile32131 : Entry :=
  ([2,0,0,1,0,1],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[.first])]⟩,
    ⟨.c,.first,.again [(.both,[]),(.first,[.both,.second])]⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile32132 : Entry :=
  ([2,0,0,1,0,1],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile32133 : Entry :=
  ([2,0,0,1,0,1],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.first] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.first,.both,.second] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.second,.again [(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile32211 : Entry :=
  ([2,0,0,2,0,0,0],[1,0,2],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [] (.down .both [.first,.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .both [] (.down .first [.first,.both,.second,.second] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.both,.first,.both]),(.second,[])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again [(.first,[])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second,.second]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile32212 : Entry :=
  ([2,0,0,2,0,0,0],[1,1,1,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.first] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.both,.second] (.down .first [.first] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.both,.first,.both]),(.second,[])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[.second])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again [(.first,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second,.second]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile32213 : Entry :=
  ([2,0,0,2,0,0,0],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.first] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.a,.first,.again [(.first,[.both,.second,.both]),(.first,[])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.both,.second]),(.second,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile32221 : Entry :=
  ([2,0,0,2,0,0,0],[1,1,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.first] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.both,.first,.both]),(.second,[])]⟩,
    ⟨.c,.first,.again [(.first,[.both])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.first])]⟩,
    ⟨.a,.first,.again [(.first,[])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second,.second]),(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[.second])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile32222 : Entry :=
  ([2,0,0,2,0,0,0],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.first,.first] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.first,.both,.second,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.both,.first,.both]),(.second,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again [(.first,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second,.second]),(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile32223 : Entry :=
  ([2,0,0,2,0,0,0],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.first] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.first,.again [(.first,[.both,.second,.both]),(.first,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.both,.second]),(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile32231 : Entry :=
  ([2,0,0,2,0,0,0],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both,.both]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second,.second]),(.both,[.first])]⟩,
    ⟨.c,.first,.again [(.both,[]),(.first,[.both,.second])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile32232 : Entry :=
  ([2,0,0,2,0,0,0],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both,.both]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.both,.second]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile32233 : Entry :=
  ([2,0,0,2,0,0,0],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.first] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.first,.both,.second] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.second,.both,.first]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second,.second]),(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile32311 : Entry :=
  ([3,0,0,1,0,0,0,0],[1,0,2],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.second] (.down .both [] (.down .both [.first,.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .both [] (.down .first [.first,.both,.second,.second] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.both,.first]),(.second,[])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again [(.first,[])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile32312 : Entry :=
  ([3,0,0,1,0,0,0,0],[1,1,1,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.second] (.down .both [.first] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.both,.second] (.down .first [.first] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.both,.first]),(.second,[])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[.second])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again [(.first,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile32313 : Entry :=
  ([3,0,0,1,0,0,0,0],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [] (.down .both [.first] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.a,.first,.again [(.first,[.both,.second]),(.first,[])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.both]),(.second,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile32321 : Entry :=
  ([3,0,0,1,0,0,0,0],[1,1,0,1],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.second] (.down .both [.first] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.both,.first]),(.second,[])]⟩,
    ⟨.c,.first,.again [(.first,[.both])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.first])]⟩,
    ⟨.a,.first,.again [(.first,[])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[.second])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile32322 : Entry :=
  ([3,0,0,1,0,0,0,0],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.second] (.down .both [.first,.first] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.first,.both,.second,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.both,.first]),(.second,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again [(.first,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile32323 : Entry :=
  ([3,0,0,1,0,0,0,0],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [.first] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.first,.again [(.first,[.both,.second]),(.first,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.both]),(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile32331 : Entry :=
  ([3,0,0,1,0,0,0,0],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[.first])]⟩,
    ⟨.c,.first,.again [(.both,[]),(.first,[.both,.second])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile32332 : Entry :=
  ([3,0,0,1,0,0,0,0],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile32333 : Entry :=
  ([3,0,0,1,0,0,0,0],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile33111 : Entry :=
  ([3,0,0,0,0,0,1],[1,0,2],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both,.second] (.down .second [] (.down .second [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [.first,.both,.second] .stay))⟩,
    ⟨.b,.first,.again [(.both,[]),(.first,[.both,.first])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile33112 : Entry :=
  ([3,0,0,0,0,0,1],[1,1,1,0],
   [⟨.a,.both,.fresh .both [.second,.both,.first] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.second,.fresh .second [.second,.both] (.down .second [] (.down .second [] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .both [.both] (.down .second [.both,.first] .stay))⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.first]),(.both,[.both])]⟩,
    ⟨.a,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩])

private def profile33113 : Entry :=
  ([3,0,0,0,0,0,1],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.both] (.down .both [] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [.both] (.down .both [] (.down .first [.both,.second] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile33121 : Entry :=
  ([3,0,0,0,0,0,1],[1,1,0,1],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both,.second] (.down .second [] (.down .second [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.first,.again [(.first,[.both]),(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.first])]⟩,
    ⟨.c,.first,.again [(.first,[.both,.second])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile33122 : Entry :=
  ([3,0,0,0,0,0,1],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both,.second] (.down .second [] (.down .second [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.first,.both,.second] (.down .both [] .stay))⟩,
    ⟨.b,.first,.again [(.first,[.both,.first]),(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile33123 : Entry :=
  ([3,0,0,0,0,0,1],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.both] (.down .both [.first] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .both [.both] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile33131 : Entry :=
  ([3,0,0,0,0,0,1],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.first])]⟩,
    ⟨.c,.first,.again [(.both,[]),(.first,[.both,.second])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile33132 : Entry :=
  ([3,0,0,0,0,0,1],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.first]),(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[.both,.second]),(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile33133 : Entry :=
  ([3,0,0,0,0,0,1],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile33211 : Entry :=
  ([3,0,0,0,0,1,0,0],[1,0,2],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both,.second] (.down .second [] (.down .second [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [.first,.both,.second] .stay))⟩,
    ⟨.b,.first,.again [(.both,[]),(.first,[.both,.first])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile33212 : Entry :=
  ([3,0,0,0,0,1,0,0],[1,1,1,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.second,.fresh .second [.second,.both] (.down .second [] (.down .second [] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .both [.both] (.down .second [.both,.first] .stay))⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.both,[.both]),(.first,[.both])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩])

private def profile33213 : Entry :=
  ([3,0,0,0,0,1,0,0],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.both] (.down .both [] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [.both] (.down .both [] (.down .first [.both,.second] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile33221 : Entry :=
  ([3,0,0,0,0,1,0,0],[1,1,0,1],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both,.second] (.down .second [] (.down .second [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.first,.again [(.first,[.both]),(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.first])]⟩,
    ⟨.c,.first,.again [(.first,[.both,.second])]⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile33222 : Entry :=
  ([3,0,0,0,0,1,0,0],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both,.second] (.down .second [] (.down .second [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.first,.both,.second] (.down .both [] .stay))⟩,
    ⟨.b,.first,.again [(.first,[.both,.first]),(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile33223 : Entry :=
  ([3,0,0,0,0,1,0,0],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.both] (.down .both [.first] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .both [.both] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile33231 : Entry :=
  ([3,0,0,0,0,1,0,0],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.first])]⟩,
    ⟨.c,.first,.again [(.both,[]),(.first,[.both,.second])]⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile33232 : Entry :=
  ([3,0,0,0,0,1,0,0],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.first]),(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[.both,.second]),(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile33233 : Entry :=
  ([3,0,0,0,0,1,0,0],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile33311 : Entry :=
  ([4,0,0,0,0,0,0,0,0],[1,0,2],
   [⟨.a,.both,.fresh .both [.second,.both,.first,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.second,.second] (.down .both [] (.down .both [.first,.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .both [] (.down .first [.first,.both,.second,.second] .stay))⟩,
    ⟨.a,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile33312 : Entry :=
  ([4,0,0,0,0,0,0,0,0],[1,1,1,0],
   [⟨.a,.both,.fresh .both [.second,.both,.first,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.second,.second] (.down .both [.first] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.both,.second] (.down .first [.first] .stay))⟩,
    ⟨.a,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[.second])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile33313 : Entry :=
  ([4,0,0,0,0,0,0,0,0],[2,0,1,0,0],
   [⟨.a,.both,.fresh .both [.first,.both,.second,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.both,.second] (.down .both [] (.down .both [.first] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.a,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile33321 : Entry :=
  ([4,0,0,0,0,0,0,0,0],[1,1,0,1],
   [⟨.a,.both,.fresh .both [.second,.both,.first,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.second,.second] (.down .both [.first] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.first,.again [(.first,[.both])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.first])]⟩,
    ⟨.a,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[.second])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile33322 : Entry :=
  ([4,0,0,0,0,0,0,0,0],[1,2,0,0,0],
   [⟨.a,.both,.fresh .both [.second,.both,.first,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.second,.second] (.down .both [.first,.first] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.first,.both,.second,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile33323 : Entry :=
  ([4,0,0,0,0,0,0,0,0],[2,1,0,0,0,0],
   [⟨.a,.both,.fresh .both [.first,.both,.second,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.both,.second] (.down .both [.first] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile33331 : Entry :=
  ([4,0,0,0,0,0,0,0,0],[2,0,0,0,1],
   [⟨.a,.both,.fresh .both [.both,.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second,.second] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.first])]⟩,
    ⟨.c,.first,.again [(.both,[]),(.first,[.both,.second])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile33332 : Entry :=
  ([4,0,0,0,0,0,0,0,0],[2,0,0,1,0,0],
   [⟨.a,.both,.fresh .both [.both,.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second,.second] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.first]),(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[.both,.second]),(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile33333 : Entry :=
  ([4,0,0,0,0,0,0,0,0],[3,0,0,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both,.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.both,.second] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private structure Chunk (n : ℕ) where
  items : List Entry
  size : items.length=n
  valid : items.all (fun e => accepts e.1 e.2.1 e.2.2)=true
private def join {m n : ℕ} (a : Chunk m) (b : Chunk n) : Chunk (m+n) :=
  ⟨a.items++b.items,by rw [List.length_append,a.size,b.size],
    by rw [List.all_append,a.valid,b.valid]; rfl⟩
private def group0 : Chunk 9 :=
  ⟨[profile11111,profile11112,profile11113,profile11121,profile11122,profile11123,profile11131,profile11132,profile11133],rfl,rfl⟩
private def group1 : Chunk 9 :=
  ⟨[profile11211,profile11212,profile11213,profile11221,profile11222,profile11223,profile11231,profile11232,profile11233],rfl,rfl⟩
private def group2 : Chunk 9 :=
  ⟨[profile11311,profile11312,profile11313,profile11321,profile11322,profile11323,profile11331,profile11332,profile11333],rfl,rfl⟩
private def group3 : Chunk 9 :=
  ⟨[profile12111,profile12112,profile12113,profile12121,profile12122,profile12123,profile12131,profile12132,profile12133],rfl,rfl⟩
private def group4 : Chunk 9 :=
  ⟨[profile12211,profile12212,profile12213,profile12221,profile12222,profile12223,profile12231,profile12232,profile12233],rfl,rfl⟩
private def group5 : Chunk 9 :=
  ⟨[profile12311,profile12312,profile12313,profile12321,profile12322,profile12323,profile12331,profile12332,profile12333],rfl,rfl⟩
private def group6 : Chunk 9 :=
  ⟨[profile13111,profile13112,profile13113,profile13121,profile13122,profile13123,profile13131,profile13132,profile13133],rfl,rfl⟩
private def group7 : Chunk 9 :=
  ⟨[profile13211,profile13212,profile13213,profile13221,profile13222,profile13223,profile13231,profile13232,profile13233],rfl,rfl⟩
private def group8 : Chunk 9 :=
  ⟨[profile13311,profile13312,profile13313,profile13321,profile13322,profile13323,profile13331,profile13332,profile13333],rfl,rfl⟩
private def group9 : Chunk 9 :=
  ⟨[profile21111,profile21112,profile21113,profile21121,profile21122,profile21123,profile21131,profile21132,profile21133],rfl,rfl⟩
private def group10 : Chunk 9 :=
  ⟨[profile21211,profile21212,profile21213,profile21221,profile21222,profile21223,profile21231,profile21232,profile21233],rfl,rfl⟩
private def group11 : Chunk 9 :=
  ⟨[profile21311,profile21312,profile21313,profile21321,profile21322,profile21323,profile21331,profile21332,profile21333],rfl,rfl⟩
private def group12 : Chunk 9 :=
  ⟨[profile22111,profile22112,profile22113,profile22121,profile22122,profile22123,profile22131,profile22132,profile22133],rfl,rfl⟩
private def group13 : Chunk 9 :=
  ⟨[profile22211,profile22212,profile22213,profile22221,profile22222,profile22223,profile22231,profile22232,profile22233],rfl,rfl⟩
private def group14 : Chunk 9 :=
  ⟨[profile22311,profile22312,profile22313,profile22321,profile22322,profile22323,profile22331,profile22332,profile22333],rfl,rfl⟩
private def group15 : Chunk 9 :=
  ⟨[profile23111,profile23112,profile23113,profile23121,profile23122,profile23123,profile23131,profile23132,profile23133],rfl,rfl⟩
private def group16 : Chunk 9 :=
  ⟨[profile23211,profile23212,profile23213,profile23221,profile23222,profile23223,profile23231,profile23232,profile23233],rfl,rfl⟩
private def group17 : Chunk 9 :=
  ⟨[profile23311,profile23312,profile23313,profile23321,profile23322,profile23323,profile23331,profile23332,profile23333],rfl,rfl⟩
private def group18 : Chunk 9 :=
  ⟨[profile31111,profile31112,profile31113,profile31121,profile31122,profile31123,profile31131,profile31132,profile31133],rfl,rfl⟩
private def group19 : Chunk 9 :=
  ⟨[profile31211,profile31212,profile31213,profile31221,profile31222,profile31223,profile31231,profile31232,profile31233],rfl,rfl⟩
private def group20 : Chunk 9 :=
  ⟨[profile31311,profile31312,profile31313,profile31321,profile31322,profile31323,profile31331,profile31332,profile31333],rfl,rfl⟩
private def group21 : Chunk 9 :=
  ⟨[profile32111,profile32112,profile32113,profile32121,profile32122,profile32123,profile32131,profile32132,profile32133],rfl,rfl⟩
private def group22 : Chunk 9 :=
  ⟨[profile32211,profile32212,profile32213,profile32221,profile32222,profile32223,profile32231,profile32232,profile32233],rfl,rfl⟩
private def group23 : Chunk 9 :=
  ⟨[profile32311,profile32312,profile32313,profile32321,profile32322,profile32323,profile32331,profile32332,profile32333],rfl,rfl⟩
private def group24 : Chunk 9 :=
  ⟨[profile33111,profile33112,profile33113,profile33121,profile33122,profile33123,profile33131,profile33132,profile33133],rfl,rfl⟩
private def group25 : Chunk 9 :=
  ⟨[profile33211,profile33212,profile33213,profile33221,profile33222,profile33223,profile33231,profile33232,profile33233],rfl,rfl⟩
private def group26 : Chunk 9 :=
  ⟨[profile33311,profile33312,profile33313,profile33321,profile33322,profile33323,profile33331,profile33332,profile33333],rfl,rfl⟩
private def allProfiles : Chunk 243 := (join (join (join (join (join group0 group1) (join group2 group3)) (join (join group4 group5) (join group6 group7))) (join (join (join group8 group9) (join group10 group11)) (join (join group12 group13) (join group14 group15)))) (join (join (join (join group16 group17) (join group18 group19)) (join (join group20 group21) (join group22 group23))) (join (join group24 group25) group26)))
def entries : List Entry := allProfiles.items
theorem size : entries.length=243 := allProfiles.size
theorem checked : entries.all (fun e => accepts e.1 e.2.1 e.2.2)=true := allProfiles.valid
theorem triangle (g : Family) (mem : ∃ e ∈ entries, e.1=g.leftRecord ∧ e.2.1=g.rightRecord)
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨e,he,hl,hr⟩ := mem
  have ok := List.all_eq_true.mp checked e he
  exact certificate g e.2.2 (by simpa only [hl,hr] using ok) floor win
end W19FourLeafWords

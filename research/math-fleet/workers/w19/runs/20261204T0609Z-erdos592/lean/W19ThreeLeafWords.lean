/- SPDX-License-Identifier: Apache-2.0
Finite physical event certificates generated from all ternary adjacent-gap profiles
with 3 left and 2 right leaves, and rechecked by Lean.
-/
import W19ExactWord
namespace W19ThreeLeafWords
open W19ExactBoard W19ExactWord W19ExactChoices W19ExactFinish W19GlobalTurns
abbrev Entry := List ℕ × List ℕ × List Event

private def profile111 : Entry :=
  ([1,0,2],[1,0,1],
   [⟨.a,.both,.fresh .both [] (.down .both [] (.down .both [.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [] (.down .both [.both,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile112 : Entry :=
  ([1,0,2],[1,1,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [] (.down .both [.second,.both,.first] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.first] (.down .both [.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile113 : Entry :=
  ([1,0,2],[2,0,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [] (.down .both [.second,.both,.first] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [] (.down .both [.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile121 : Entry :=
  ([1,1,1,0],[1,0,1],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.second] (.down .both [.both] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile122 : Entry :=
  ([1,1,1,0],[1,1,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩])

private def profile123 : Entry :=
  ([1,1,1,0],[2,0,0,0,0],
   [⟨.a,.first,.fresh .both [] (.down .both [.both] (.down .first [.both,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.both] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[.second])]⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile131 : Entry :=
  ([2,0,1,0,0],[1,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile132 : Entry :=
  ([2,0,1,0,0],[1,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.first] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile133 : Entry :=
  ([2,0,1,0,0],[2,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile211 : Entry :=
  ([1,1,0,1],[1,0,1],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.second] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .both [] (.down .first [.both,.second] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile212 : Entry :=
  ([1,1,0,1],[1,1,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile213 : Entry :=
  ([1,1,0,1],[2,0,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.second] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile221 : Entry :=
  ([1,2,0,0,0],[1,0,1],
   [⟨.a,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.second,.second] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .both [] (.down .first [.both,.second] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile222 : Entry :=
  ([1,2,0,0,0],[1,1,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both,.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.both,.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile223 : Entry :=
  ([1,2,0,0,0],[2,0,0,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.second,.both,.first] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.second,.second] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile231 : Entry :=
  ([2,1,0,0,0,0],[1,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.second] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .both [] (.down .first [.both,.second] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile232 : Entry :=
  ([2,1,0,0,0,0],[1,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile233 : Entry :=
  ([2,1,0,0,0,0],[2,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩])

private def profile311 : Entry :=
  ([2,0,0,0,1],[1,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .both [] (.down .first [.both,.second] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile312 : Entry :=
  ([2,0,0,0,1],[1,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.first] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩])

private def profile313 : Entry :=
  ([2,0,0,0,1],[2,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[.second])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile321 : Entry :=
  ([2,0,0,1,0,0],[1,0,1],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .both [] (.down .first [.both,.second] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile322 : Entry :=
  ([2,0,0,1,0,0],[1,1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.first] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[.second]),(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile323 : Entry :=
  ([2,0,0,1,0,0],[2,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile331 : Entry :=
  ([3,0,0,0,0,0,0],[1,0,1],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.second] (.down .both [] (.down .both [.first] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .both [] (.down .first [.both,.second] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile332 : Entry :=
  ([3,0,0,0,0,0,0],[1,1,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second,.second] (.down .both [.first] (.down .both [] .stay))⟩,
    ⟨.c,.first,.fresh .both [] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

private def profile333 : Entry :=
  ([3,0,0,0,0,0,0],[2,0,0,0,0],
   [⟨.a,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both,.second] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

def entries : List Entry := [profile111,profile112,profile113,profile121,profile122,profile123,profile131,profile132,profile133,profile211,profile212,profile213,profile221,profile222,profile223,profile231,profile232,profile233,profile311,profile312,profile313,profile321,profile322,profile323,profile331,profile332,profile333]
theorem size : entries.length=27 := rfl
theorem checked : entries.all (fun e => accepts e.1 e.2.1 e.2.2)=true := rfl
theorem triangle (g : Family) (mem : ∃ e ∈ entries, e.1=g.leftRecord ∧ e.2.1=g.rightRecord)
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨e,he,hl,hr⟩ := mem
  have ok := List.all_eq_true.mp checked e he
  exact certificate g e.2.2 (by simpa only [hl,hr] using ok) floor win
end W19ThreeLeafWords

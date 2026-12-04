/- SPDX-License-Identifier: Apache-2.0
Finite physical event certificates generated from all ternary adjacent-gap profiles
with 2 left and 1 right leaves, and rechecked by Lean.
-/
import W19ExactWord
namespace W19TwoLeafWords
open W19ExactBoard W19ExactWord W19ExactChoices W19ExactFinish W19GlobalTurns
abbrev Entry := List ℕ × List ℕ × List Event

private def profile1 : Entry :=
  ([1,0,1],[1,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [] (.down .both [.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩])

private def profile2 : Entry :=
  ([1,1,0,0],[1,0,0],
   [⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [] (.down .both [.second] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩])

private def profile3 : Entry :=
  ([2,0,0,0,0],[1,0,0],
   [⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[])]⟩])

def entries : List Entry := [profile1,profile2,profile3]
theorem size : entries.length=3 := rfl
theorem checked : entries.all (fun e => accepts e.1 e.2.1 e.2.2)=true := rfl
theorem triangle (g : Family) (mem : ∃ e ∈ entries, e.1=g.leftRecord ∧ e.2.1=g.rightRecord)
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨e,he,hl,hr⟩ := mem
  have ok := List.all_eq_true.mp checked e he
  exact certificate g e.2.2 (by simpa only [hl,hr] using ok) floor win
end W19TwoLeafWords

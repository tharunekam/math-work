/- SPDX-License-Identifier: Apache-2.0 -/
import W19GapSchedule
import W19AnalyticCover
namespace W19SevenSuccessorCase
open W19ExactBoard W19ExactWord W19ExactChoices W19GapSchedule W19FamilyReduction
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [2,1,1,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both,.first,.first,.both,.second,.second] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [] (.down .second [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .second [.both,.both,.first] (.down .second [] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.second,.second,.both])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.both,.first]),(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.first,.first,.both])]⟩,
    ⟨.c,.both,.again [(.both,[.first,.first,.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩]
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[1,2,0,3,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
theorem outside : W19AnalyticCover.recognizes [.one,.one,.one,.one,.three,.one] [.two,.one,.one,.one,.two]=false := rfl
end W19SevenSuccessorCase

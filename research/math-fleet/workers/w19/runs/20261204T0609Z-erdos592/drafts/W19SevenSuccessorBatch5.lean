/- SPDX-License-Identifier: Apache-2.0 -/
import W19GapSchedule
namespace W19SevenSuccessorBatch5
open W19ExactBoard W19ExactWord W19ExactChoices W19GapSchedule W19FamilyReduction
set_option maxHeartbeats 4000000
namespace p11113123322
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [2,3,3,2,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.both,.first,.first,.both,.second] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first,.both] (.down .both [.first] (.down .both [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .both [.second,.both,.first] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.second]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[.both,.first]),(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.both])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again [(.first,[.first,.first]),(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩]
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[3,1,0,0,0,0,2,0,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113123322
namespace p11113131112
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [3,1,1,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both,.first,.first,.both,.second,.second] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.both,[.both]),(.second,[.second,.second,.both,.first,.first,.first])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.both,[.first]),(.first,[.first,.first,.both,.second])]⟩,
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
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩]
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[2,0,0,1,3,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113131112
namespace p11113131122
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [3,1,1,2,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both,.first,.first,.both,.second,.second] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.first,.both]),(.second,[.second,.second])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.first,.first])]⟩,
    ⟨.b,.first,.again [(.first,[.both,.first]),(.first,[.first,.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩]
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[2,0,0,2,2,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113131122
namespace p11113131212
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [3,1,2,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both,.first,.both,.both,.second] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.both,.first]),(.second,[.second])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.first])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.both,.first]),(.first,[.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again [(.both,[.first])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩]
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[2,0,0,2,1,1,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113131212
namespace p11113131222
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [3,1,2,2,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both,.first,.first,.both,.second,.second] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.second,.both,.first,.first,.both]),(.second,[.second])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.first])]⟩,
    ⟨.b,.first,.again [(.first,[.first,.both,.first]),(.first,[.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩]
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[2,0,0,3,1,0,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113131222
namespace p11113131312
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [3,1,3,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both,.first,.both,.both,.second] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first,.both] (.down .both [] (.down .both [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.second,.both,.first] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.both,[.second]),(.second,[.both,.first])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[]),(.first,[.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.first]),(.both,[.both])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again [(.first,[.first]),(.first,[.first])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩]
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[3,0,0,0,1,1,1,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113131312
namespace p11113131322
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [3,1,3,2,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.second,.both,.first,.first,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first,.both] (.down .both [] (.down .both [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .first [.both,.second,.both] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.both,[]),(.first,[.both])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.first,.both]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[]),(.first,[.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[.both,.first]),(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩]
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[3,0,0,0,1,2,0,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113131322
namespace p11113132112
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [3,2,1,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both,.both,.first,.both,.second] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.both,.first]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.second,.both])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.both,.first]),(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.first,.both])]⟩,
    ⟨.c,.both,.again [(.both,[.first,.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩]
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[2,0,0,2,0,2,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113132112
end W19SevenSuccessorBatch5

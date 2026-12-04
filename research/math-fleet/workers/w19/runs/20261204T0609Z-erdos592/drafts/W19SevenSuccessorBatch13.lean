/- SPDX-License-Identifier: Apache-2.0 -/
import W19GapSchedule
namespace W19SevenSuccessorBatch13
open W19ExactBoard W19ExactWord W19ExactChoices W19GapSchedule W19FamilyReduction
set_option maxHeartbeats 4000000
namespace p11121122113
abbrev X : List ℕ := [1,1,1,2,1,1]
abbrev Y : List ℕ := [2,2,1,1,3]
def word : List Event := [
    ⟨.a,.both,.fresh .both [] (.down .both [.both] (.down .both [.both,.first,.both,.second] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first] (.down .both [.first,.both] (.down .both [.second,.second,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.second,.both,.first] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.second])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both,.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again [(.first,[.first,.first])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.second,[.both,.both,.first])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.both,.again []⟩]
theorem records : architectRecord (true,X)=[1,1,3,2] ∧ architectRecord (true,Y)=[2,2,0,0,2,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11121122113
namespace p11121123112
abbrev X : List ℕ := [1,1,1,2,1,1]
abbrev Y : List ℕ := [2,3,1,1,2]
def word : List Event := [
    ⟨.a,.first,.fresh .both [] (.down .both [.both] (.down .first [.first,.both,.both,.second,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.both] (.down .first [.first] (.down .first [] .stay))⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both]),(.both,[.second,.both,.both])]⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.both,[.both]),(.first,[.both,.both,.second])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[.both,.both])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.both,.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩]
theorem records : architectRecord (true,X)=[1,1,3,2] ∧ architectRecord (true,Y)=[2,1,0,0,1,2,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11121123112
namespace p11121123113
abbrev X : List ℕ := [1,1,1,2,1,1]
abbrev Y : List ℕ := [2,3,1,1,3]
def word : List Event := [
    ⟨.a,.first,.fresh .both [] (.down .both [.both] (.down .first [.first,.both,.both,.second,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.both,.first] (.down .first [.first] (.down .first [] .stay))⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[.second,.both,.both])]⟩,
    ⟨.c,.both,.fresh .both [.first,.both,.second] (.down .both [.both] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[]),(.first,[.first,.first])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.second,[.both,.both,.first])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[.second,.second])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[.second,.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩]
theorem records : architectRecord (true,X)=[1,1,3,2] ∧ architectRecord (true,Y)=[3,1,0,0,0,2,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11121123113
namespace p11121131112
abbrev X : List ℕ := [1,1,1,2,1,1]
abbrev Y : List ℕ := [3,1,1,1,2]
def word : List Event := [
    ⟨.a,.first,.fresh .both [] (.down .both [.both] (.down .first [.both,.both,.both,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.both] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both]),(.both,[.both,.both,.both])]⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again [(.both,[.both]),(.both,[.first,.both,.both,.second])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[.both,.both])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[.both,.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩]
theorem records : architectRecord (true,X)=[1,1,3,2] ∧ architectRecord (true,Y)=[2,0,0,1,3,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11121131112
namespace p11121131113
abbrev X : List ℕ := [1,1,1,2,1,1]
abbrev Y : List ℕ := [3,1,1,1,3]
def word : List Event := [
    ⟨.a,.first,.fresh .both [] (.down .both [.both] (.down .first [.both,.first,.both,.second,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.both,.first] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[.first,.both,.both,.second])]⟩,
    ⟨.c,.both,.fresh .both [.first,.both,.second] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again [(.first,[]),(.first,[.first,.first,.first])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.second,[.both,.both,.first])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[.second,.second,.second])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[.second,.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩]
theorem records : architectRecord (true,X)=[1,1,3,2] ∧ architectRecord (true,Y)=[3,0,0,0,3,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11121131113
namespace p11121132112
abbrev X : List ℕ := [1,1,1,2,1,1]
abbrev Y : List ℕ := [3,2,1,1,2]
def word : List Event := [
    ⟨.a,.first,.fresh .both [] (.down .both [.both] (.down .first [.both,.both,.both,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.both] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both,.first]),(.both,[.second,.second,.second])]⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.both,.first]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.second])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both,.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again [(.first,[.both,.first])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[.second,.both,.first])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩]
theorem records : architectRecord (true,X)=[1,1,3,2] ∧ architectRecord (true,Y)=[2,0,0,2,0,2,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11121132112
namespace p11121132113
abbrev X : List ℕ := [1,1,1,2,1,1]
abbrev Y : List ℕ := [3,2,1,1,3]
def word : List Event := [
    ⟨.a,.first,.fresh .both [] (.down .both [.both] (.down .first [.both,.both,.both,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.both,.first] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both]),(.both,[.second,.second,.second])]⟩,
    ⟨.c,.both,.fresh .both [.both,.both] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.first]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.second])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both,.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again [(.first,[.first,.first])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.second,[.both,.both,.first])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.both,.again []⟩]
theorem records : architectRecord (true,X)=[1,1,3,2] ∧ architectRecord (true,Y)=[3,0,0,1,0,2,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11121132113
namespace p11121133112
abbrev X : List ℕ := [1,1,1,2,1,1]
abbrev Y : List ℕ := [3,3,1,1,2]
def word : List Event := [
    ⟨.a,.first,.fresh .both [] (.down .both [.both] (.down .first [.first,.both,.both,.second,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.first,.both] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both]),(.both,[.both,.both,.second])]⟩,
    ⟨.c,.both,.fresh .both [.first,.both,.second] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.both,[.first]),(.first,[.both,.first])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[.second,.both,.first])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.second,.again [(.second,[.second]),(.second,[.second,.second])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[.second,.both])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.both,.again []⟩]
theorem records : architectRecord (true,X)=[1,1,3,2] ∧ architectRecord (true,Y)=[3,0,0,0,0,1,2,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11121133112
end W19SevenSuccessorBatch13

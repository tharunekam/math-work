/- SPDX-License-Identifier: Apache-2.0 -/
import W19GapSchedule
namespace W19SevenSuccessorBatch1
open W19ExactBoard W19ExactWord W19ExactChoices W19GapSchedule W19FamilyReduction
set_option maxHeartbeats 4000000
namespace p11113111122
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [1,1,1,2,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.first,.first,.first,.both,.second,.second,.second] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [] (.down .second [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .second [.both,.first,.both] (.down .second [.second,.second,.second] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.first,.first,.first])]⟩,
    ⟨.b,.first,.again [(.first,[.both,.first]),(.first,[.first,.first,.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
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
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩]
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[1,2,3,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113111122
namespace p11113111212
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [1,1,2,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.first,.first,.both,.second,.both,.second] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [] (.down .second [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .second [.both,.both,.first] (.down .second [.second,.second] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.first,.first])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.both,.first]),(.first,[.first,.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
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
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[1,2,2,1,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113111212
namespace p11113111222
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [1,1,2,2,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.first,.first,.first,.both,.second,.second,.second] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [] (.down .second [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .second [.second,.both,.first,.first,.both] (.down .second [.second,.second] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.first,.first])]⟩,
    ⟨.b,.first,.again [(.first,[.first,.both,.first]),(.first,[.first,.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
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
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[1,3,2,0,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113111222
namespace p11113111312
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [1,1,3,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both,.both,.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.both,.both,.second,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [.both,.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.both,[.both]),(.second,[.both,.first])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.both,[.first]),(.first,[.both,.second])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩]
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[2,0,2,1,1,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113111312
namespace p11113111322
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [1,1,3,2,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.both,.both,.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [] (.down .both [.both,.both,.second,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [.both,.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.first,.both]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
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
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[2,0,2,2,0,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113111322
namespace p11113112112
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [1,2,1,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.first,.both,.both,.both,.second] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [] (.down .second [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .second [.both,.both,.first] (.down .second [.second] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.second,.both,.first])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.both,.first]),(.first,[.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.first,.both])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again [(.both,[.first,.first])]⟩,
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
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[1,2,1,2,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113112112
namespace p11113112122
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [1,2,1,2,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.first,.first,.first,.both,.second,.second,.second] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [] (.down .second [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .second [.second,.both,.first,.first,.both] (.down .second [.second] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.second])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.first])]⟩,
    ⟨.b,.first,.again [(.first,[.first,.both,.first]),(.first,[.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[.first])]⟩,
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
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[1,3,1,1,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113112122
namespace p11113112212
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [1,2,2,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.first,.first,.both,.both,.second,.second] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [] (.down .second [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .second [.second,.both,.both,.first,.first] (.down .second [.second] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.first])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.first,.both,.first]),(.first,[.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[.first])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩]
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[1,3,1,0,1,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113112212
end W19SevenSuccessorBatch1

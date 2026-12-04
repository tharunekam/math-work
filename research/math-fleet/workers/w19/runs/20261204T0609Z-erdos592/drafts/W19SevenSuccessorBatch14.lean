/- SPDX-License-Identifier: Apache-2.0 -/
import W19GapSchedule
namespace W19SevenSuccessorBatch14
open W19ExactBoard W19ExactWord W19ExactChoices W19GapSchedule W19FamilyReduction
set_option maxHeartbeats 4000000
namespace p11121133113
abbrev X : List ℕ := [1,1,1,2,1,1]
abbrev Y : List ℕ := [3,3,1,1,3]
def word : List Event := [
    ⟨.a,.first,.fresh .both [] (.down .both [.both] (.down .first [.first,.both,.both,.second,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.first,.both,.first] (.down .first [] (.down .first [] .stay))⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second]),(.both,[.both,.both,.second])]⟩,
    ⟨.c,.both,.fresh .both [.first,.both,.both,.second] (.down .both [] (.down .both [] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.both,[]),(.first,[.both,.first])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[.second,.both,.first])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[]),(.both,[.second,.second])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[.second,.second])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩]
theorem records : architectRecord (true,X)=[1,1,3,2] ∧ architectRecord (true,Y)=[4,0,0,0,0,0,2,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11121133113
namespace p11123111112
abbrev X : List ℕ := [1,1,1,2,3,1]
abbrev Y : List ℕ := [1,1,1,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.second,.second,.both,.first,.first] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [.second] (.down .second [.second,.second,.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .second [.both,.first] (.down .second [.second,.second,.second,.second] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.both,.again [(.both,[.first]),(.both,[.first,.first,.first,.both])]⟩,
    ⟨.c,.first,.again [(.first,[.first,.first,.both,.first])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩]
theorem records : architectRecord (true,X)=[2,1,3,0,0,1] ∧ architectRecord (true,Y)=[1,1,4,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11123111112
namespace p11123111122
abbrev X : List ℕ := [1,1,1,2,3,1]
abbrev Y : List ℕ := [1,1,1,2,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both,.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.both,.first] (.down .both [.both,.both,.both] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.first,.both,.second] (.down .both [.both,.both,.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩]
theorem records : architectRecord (true,X)=[2,1,3,0,0,1] ∧ architectRecord (true,Y)=[1,2,3,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11123111122
namespace p11123111212
abbrev X : List ℕ := [1,1,1,2,3,1]
abbrev Y : List ℕ := [1,1,2,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.first,.first,.both,.second,.second] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [.second] (.down .second [.second,.second,.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .second [.both,.both,.first] (.down .second [.second,.second] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.first,.first])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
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
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.first])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩]
theorem records : architectRecord (true,X)=[2,1,3,0,0,1] ∧ architectRecord (true,Y)=[1,2,2,1,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11123111212
namespace p11123111222
abbrev X : List ℕ := [1,1,1,2,3,1]
abbrev Y : List ℕ := [1,1,2,2,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both,.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.first,.both,.first] (.down .both [.both,.both,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both,.first,.both,.second] (.down .both [.both,.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩]
theorem records : architectRecord (true,X)=[2,1,3,0,0,1] ∧ architectRecord (true,Y)=[1,3,2,0,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11123111222
namespace p11123111312
abbrev X : List ℕ := [1,1,1,2,3,1]
abbrev Y : List ℕ := [1,1,3,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both,.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.second] (.down .both [.both,.both,.second] .stay))⟩,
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
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.both,[.first]),(.first,[.both,.second])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩]
theorem records : architectRecord (true,X)=[2,1,3,0,0,1] ∧ architectRecord (true,Y)=[2,0,2,1,1,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11123111312
namespace p11123111322
abbrev X : List ℕ := [1,1,1,2,3,1]
abbrev Y : List ℕ := [1,1,3,2,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both,.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.second] (.down .both [.both,.both,.second] .stay))⟩,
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
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[.both,.first]),(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩]
theorem records : architectRecord (true,X)=[2,1,3,0,0,1] ∧ architectRecord (true,Y)=[2,0,2,2,0,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11123111322
namespace p11123112112
abbrev X : List ℕ := [1,1,1,2,3,1]
abbrev Y : List ℕ := [1,2,1,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.first,.both,.second,.both] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [.second] (.down .second [.second,.second,.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .second [.both,.both,.first] (.down .second [.second] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.second,.both,.first])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.both,.first]),(.first,[.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.first,.both])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[.both,.first])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩]
theorem records : architectRecord (true,X)=[2,1,3,0,0,1] ∧ architectRecord (true,Y)=[1,2,1,2,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11123112112
end W19SevenSuccessorBatch14

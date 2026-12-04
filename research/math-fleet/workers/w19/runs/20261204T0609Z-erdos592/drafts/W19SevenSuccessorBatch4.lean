/- SPDX-License-Identifier: Apache-2.0 -/
import W19GapSchedule
namespace W19SevenSuccessorBatch4
open W19ExactBoard W19ExactWord W19ExactChoices W19GapSchedule W19FamilyReduction
set_option maxHeartbeats 4000000
namespace p11113122212
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [2,2,2,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.first,.first,.both,.both,.second,.second] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [] (.down .second [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .second [.second,.second,.both,.both,.first,.first,.first] (.down .second [] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.first,.first,.both,.first]),(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[.first])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩]
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[1,4,0,0,0,1,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113122212
namespace p11113122312
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [2,2,3,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.second,.both,.first,.first,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.first,.first] (.down .both [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .both [.both] (.down .first [.first,.both,.second,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.both,[.both]),(.second,[.both,.first])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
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
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[2,2,0,0,0,1,1,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113122312
namespace p11113122322
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [2,2,3,2,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.second,.both,.first,.first,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.first,.first] (.down .both [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .both [.both] (.down .first [.first,.both,.second,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.first,.both]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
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
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[2,2,0,0,0,2,0,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113122322
namespace p11113123112
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [2,3,1,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.both,.first,.first,.both,.second] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.first] (.down .both [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .both [.both] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.both,[.both]),(.second,[.second,.both,.first,.first])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.both,[.first]),(.first,[.first,.both,.second])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩]
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[2,1,0,0,1,2,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113123112
namespace p11113123122
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [2,3,1,2,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.both,.first,.first,.both,.second] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.first] (.down .both [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .both [.both] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.first,.both]),(.second,[.second])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.first])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[.both,.first]),(.first,[.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩]
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[2,1,0,0,2,1,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113123122
namespace p11113123212
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [2,3,2,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.both,.first,.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.first] (.down .both [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .both [.both] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.both,.first]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[.both,.first]),(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both])]⟩,
    ⟨.c,.both,.again [(.both,[.first])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩]
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[2,1,0,0,2,0,1,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113123212
namespace p11113123222
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [2,3,2,2,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.both,.first,.first,.both,.second] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.first] (.down .both [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .both [.both] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.second,.both,.first,.first,.both]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[.first,.both,.first]),(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩]
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[2,1,0,0,3,0,0,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113123222
namespace p11113123312
abbrev X : List ℕ := [1,1,1,1,3,1]
abbrev Y : List ℕ := [2,3,3,1,2]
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
    ⟨.c,.second,.again [(.both,[.second]),(.second,[.both])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.both,.again [(.both,[.first]),(.both,[.both])]⟩,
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
theorem records : architectRecord (true,X)=[2,0,4,0,1] ∧ architectRecord (true,Y)=[3,1,0,0,0,0,1,1,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113123312
end W19SevenSuccessorBatch4

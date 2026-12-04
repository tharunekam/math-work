/- SPDX-License-Identifier: Apache-2.0 -/
import W19GapSchedule
namespace W19SevenSuccessorBatch9
open W19ExactBoard W19ExactWord W19ExactChoices W19GapSchedule W19FamilyReduction
set_option maxHeartbeats 4000000
namespace p11113222322
abbrev X : List ℕ := [1,1,1,1,3,2]
abbrev Y : List ℕ := [2,2,3,2,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.second,.both,.first,.both,.first] .stay))⟩,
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
    ⟨.c,.second,.again [(.second,[.both,.both,.first]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both,.first]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.second,.again [(.second,[.both,.first]),(.second,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩]
theorem records : architectRecord (true,X)=[2,0,4,1,0,0] ∧ architectRecord (true,Y)=[2,2,0,0,0,2,0,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113222322
namespace p11113223112
abbrev X : List ℕ := [1,1,1,1,3,2]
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
    ⟨.b,.first,.again [(.both,[.both]),(.first,[.first,.both])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩]
theorem records : architectRecord (true,X)=[2,0,4,1,0,0] ∧ architectRecord (true,Y)=[2,1,0,0,1,2,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113223112
namespace p11113223122
abbrev X : List ℕ := [1,1,1,1,3,2]
abbrev Y : List ℕ := [2,3,1,2,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.both,.both,.both,.first] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.first] (.down .both [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .both [.both] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.both,.first]),(.second,[.second])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.first])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both,.first]),(.both,[.first])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.second,.again [(.second,[.both,.first]),(.second,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩]
theorem records : architectRecord (true,X)=[2,0,4,1,0,0] ∧ architectRecord (true,Y)=[2,1,0,0,2,1,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113223122
namespace p11113223212
abbrev X : List ℕ := [1,1,1,1,3,2]
abbrev Y : List ℕ := [2,3,2,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.both,.both,.first,.both] .stay))⟩,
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
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both,.first]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.second,[.both,.first]),(.second,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩]
theorem records : architectRecord (true,X)=[2,0,4,1,0,0] ∧ architectRecord (true,Y)=[2,1,0,0,2,0,1,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113223212
namespace p11113223222
abbrev X : List ℕ := [1,1,1,1,3,2]
abbrev Y : List ℕ := [2,3,2,2,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.both,.both,.first,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.first] (.down .both [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .both [.both] (.down .first [.both,.second] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.second,.both,.both,.first,.first]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.first,.both,.first]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again [(.second,[.both,.first]),(.second,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩]
theorem records : architectRecord (true,X)=[2,0,4,1,0,0] ∧ architectRecord (true,Y)=[2,1,0,0,3,0,0,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113223222
namespace p11113223312
abbrev X : List ℕ := [1,1,1,1,3,2]
abbrev Y : List ℕ := [2,3,3,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [] (.down .both [.second,.second,.both,.first,.first,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.first,.both] (.down .both [.first] (.down .both [.second,.second,.second,.second] .stay))⟩,
    ⟨.c,.first,.fresh .first [.both,.second,.both] (.down .first [.first] (.down .first [] .stay))⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.second]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.both,[.both]),(.second,[.both,.first])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[]),(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.both,[.both]),(.first,[.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩]
theorem records : architectRecord (true,X)=[2,0,4,1,0,0] ∧ architectRecord (true,Y)=[3,1,0,0,0,0,1,1,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113223312
namespace p11113223322
abbrev X : List ℕ := [1,1,1,1,3,2]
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
    ⟨.b,.both,.again [(.both,[.both,.first]),(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[.first,.first]),(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again [(.second,[.both,.first]),(.second,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩]
theorem records : architectRecord (true,X)=[2,0,4,1,0,0] ∧ architectRecord (true,Y)=[3,1,0,0,0,0,2,0,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113223322
namespace p11113231112
abbrev X : List ℕ := [1,1,1,1,3,2]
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
    ⟨.b,.first,.again [(.both,[.both]),(.first,[.first,.first,.both])]⟩,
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
    ⟨.a,.both,.again [(.both,[.both]),(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩]
theorem records : architectRecord (true,X)=[2,0,4,1,0,0] ∧ architectRecord (true,Y)=[2,0,0,1,3,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11113231112
end W19SevenSuccessorBatch9
